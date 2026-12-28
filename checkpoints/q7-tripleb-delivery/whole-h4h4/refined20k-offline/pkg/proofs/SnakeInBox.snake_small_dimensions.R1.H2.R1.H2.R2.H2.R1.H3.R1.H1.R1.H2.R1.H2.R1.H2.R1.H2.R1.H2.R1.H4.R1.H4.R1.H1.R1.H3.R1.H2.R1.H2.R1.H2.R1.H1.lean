import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21442784d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446784f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x1aa25449815) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c631461883)) (.fork (leaf 0x1ae1642b817) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x2022043c841) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xb615c29813) (leaf 0x120810))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e434859) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x108a0f) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1a21842884d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc33857) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1c61ac33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1b21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10a16d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b44682d) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1aa1742a845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3946686d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x15a29416825)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xba16c2681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14224447889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61dc39853) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb0d5a2b2)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1a21842884f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x10aa13) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5d03a)) (.fork (leaf 0x117197) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca334648c5)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1aa15429815) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1181f7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x13783e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1be36c678cb)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1a615c2a853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1dc33837) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c31827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642a849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b454831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1141bf)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1121ef)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47c881)) (.fork (leaf 0x1a626c49883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb4d62234)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc214427849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c678c7)) (.fork (leaf 0xbe15c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xee15c23817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14622c41803) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21b43584d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba16c2684b)) (.fork (leaf 0x1121ab) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe616c29843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc611421803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d63346588b)) (.fork (leaf 0x1b616c2981b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x104139) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2444788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021c436851) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762d459893) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d454839)) (.fork (leaf 0xb615c2a853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3b4758ab)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1c619c31823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1b21642b849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15626c45883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec3686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x10c145) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xc21742681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a224446889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1181df)) (.fork (leaf 0x1e61dc39853) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc214426849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21d42a835) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c4784f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x79072)) (.fork (leaf 0x1762744d88b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e638c69873)) (.fork (leaf 0x15226444809) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xb215422815) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1111a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xba16c2a84d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x11318f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be36c6b8d3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe615429843) (leaf 0xc758723e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234467851)) (.fork (leaf 0xee19c31827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xba1340e80d)) (.fork (leaf 0x15629c51883) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e334658c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de37c688cf)) (.fork (leaf 0xc217c2b81f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e470881)) (.fork (leaf 0x16a2744a893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xa213c26811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x20220430841) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe615c29843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234466851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d636c668cb)) (.fork (leaf 0x1b616c2984b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c437851) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822e45a899)) (.fork (leaf 0x1a21c42884d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x10e1e9)) (.fork (leaf 0xfe1dc39857) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e31c61847)) (.fork (leaf 0xc21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623c45883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0x106605262))) (.fork (.fork (leaf 0x103145) (leaf 0xde19c17827)) (.fork (leaf 0x1131a7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x1a224447889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1141df)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b899)) (.fork (leaf 0x1a21c42884f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021842e851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6704e)) (.fork (leaf 0x1762744d893) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15224444809) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b42682d) (leaf 0x134838))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1aa1742c855) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742d855) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x11018f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe616c2a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac5586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467891)) (.fork (leaf 0xee1bc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x19222424809)) (.fork (leaf 0x15629451883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d232462889)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2744888d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b448831) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe1642b847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1161ef)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35462895)) (.fork (leaf 0xf61ac3184b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f470881)) (.fork (leaf 0x13a2644a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb5d64234)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1a214427849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b45588d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa15429845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xe21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c434851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ba36c668cb)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe615c2a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0xee1cc2b837) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xe61ac31823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744681d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19231c62889)) (.fork (leaf 0x1b21642b819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15a2744688b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123816))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x10d1ef)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3584b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1a625c49883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61cc31853) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11a804)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1a214426849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a472869)) (.fork (leaf 0xf21dc39867) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd619c31843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d81b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e324638c3)) (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e634c59873)) (.fork (leaf 0x1922a444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2b44682d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xea1642a815) (leaf 0x122814))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3446684d)) (.fork (leaf 0xba16c2a81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x110a1f)) (.fork (leaf 0x11718f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1da3ac728e3)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1762cc5583b)) (.fork (leaf 0xb615c29843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1bc33847) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c668cb)) (.fork (leaf 0x1b61742d81b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1101b1) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1ae1642b847) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4768e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1762b45582b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21442784d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c6588f)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x16a2744c895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19631c61883)) (.fork (leaf 0xbe15c29847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1a616c2b853) (leaf 0x120890))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e434839) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234466891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x420740c815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe214426811) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21642b849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15623445883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6589b)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea15422815) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3945686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc17827)) (.fork (leaf 0x1111a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1742d81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc778df)) (.fork (leaf 0x16224447889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61dc39833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1141b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe214427811) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1d439835) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021842f859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x6604c)) (.fork (leaf 0x1722644b889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13224444809) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xba1642a845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10d18f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746689d)) (.fork (leaf 0xee1d439833) (leaf 0x1378be))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de3ac678cb)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec598ab)) (.fork (leaf 0xb615429843) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c64851)) (.fork (leaf 0xde1a433847) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x15222414809)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a232462889)) (.fork (leaf 0xf21642a819) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744888d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x118a2f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x114a27)) (.fork (leaf 0x1021fc3d877) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f478881)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb5563234)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe214427849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca334628c3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe21b43582d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b4558a5) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe616c29813) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233448851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xf616c2581b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c436831) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c668cb)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0xae15429843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e2344678cd)) (.fork (leaf 0xe61ac31843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744681d) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1111c7)) (.fork (leaf 0xf21642b819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x10817b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc78881)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61dc39833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb355f2bc)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc54839)) (.fork (leaf 0xe214426849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe61ac33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10f1c5)) (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e638c59873)) (.fork (leaf 0x19226444809) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d89b)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45688d) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1aa1642a845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x131832))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1131a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1742d855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10ea1b)) (.fork (leaf 0x11518f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc31833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe615429813) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0xce18c23827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2744680d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10114b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x10e1b1) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xb215c23817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3446788f)) (.fork (leaf 0xc217c2781f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e460881)) (.fork (leaf 0x1aa2744a893) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11b806)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1a21442784d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x16e2644b893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212423809) (leaf 0xa213c2684b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe615c29813) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466891)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x10f18d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c436869) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1a214426811) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1101e9)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1c61cc33863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11620c05803)) (.fork (leaf 0x13a2544681d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae31c61847)) (.fork (leaf 0xf21642b849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15623c45883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x102a03) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61b43582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x109145) (leaf 0x620bc1682b)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc21742a81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16224446889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x116a2b)) (.fork (leaf 0xee1cc29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb255d2b8)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822e45b839)) (.fork (leaf 0x1a214427811) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a472869)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x73066)) (.fork (leaf 0x1b62744d893) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e638c698b3)) (.fork (leaf 0x19224444809) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1642a845) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x10f1a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0xc21742d81d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x11218f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61d439853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0xb615429813) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xde19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d234464889)) (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e22c456831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045f8b1)) (.fork (leaf 0xee17c2c857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac3182b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233c6384f)) (.fork (leaf 0xc217c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2644a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb6565234)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc214427811) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5b036)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1aa1d42a853) (leaf 0x121812))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1101d1)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1b616c2581b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x112a23)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c434831) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1da3ac668cb)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0xae15429813) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1dc33857) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xde1a433863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10413f) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232463889)) (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2744688b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1101ef)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc60881)) (.fork (leaf 0x16626c49883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc31833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb4561234)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0xc214426811) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc39857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10716d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2f45682d) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0x122894))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7a0d416825)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1742d84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12223c46889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe616c2b853) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e43b839) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e3346588b)) (.fork (leaf 0x1b617c2d853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1de1bc2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xee1642b817) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2022043f861) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61ac2582b) (leaf 0x133836))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba15426845)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x16a25449815) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbfa1dfc951077d138e1ff84050605137e7dc8fc8871b0e346fc44db871a37da26bc38d1be913561c68df289970e346f841d783ae3432264c1d71a15131e0eb8d088977075c68344b783ae34121a0c34119fd12ae1a08cfc894f0d0467d44a5868233e2251c34119ed0d0e1a18ce089130d0c66f448386863372231c34319b5117e1a18cd888bb002c668444b86b6321a224c35b1909110e1ad8c8288430d6c64043ed83aa31921a7c34f18a90f661a78c5286a30d44623438186a231121a2cc3707020d1461443d3870230921e7cb050d810d86581836082d72c0c0b543cd935e2f444d943c981460f0e28481248783259c1dfc9db13590e4e22082fe87232c542d5838f86fa0fc2058c0b105fd0e366f680011bdd0e2e0ff8b0c87130494017812a870f016458a4385810a01ea1aac9fb13fa0c021a6cb1307be00fc1f3434b96161eac5d487a8868f31740488c5e868733541908cd6868333cc67a8187961a061c58b433f9a1e344419ec1bf1619075e68083331a05046e6628cc316ba3282005c00b19663302005c38502360d6c644834918f60d54635834f18b6075c19f834106860d1c19e800b1f8e3f145f5400b80162fe219ec33d180d0d1e1a58c1086870d1c60f4341868630ba19fc33f187d075e1a68c4c82370d6c1a481d5069e0d4464e8c9f191632346438c7718f231b46338c55188e046c1a28341184e30a46118c1703ae305208dcc37023630c21c2c35b069207546578cb119420e0c64c8c8718f2319462e8b4918bd0e0e6508c8b16ae32321c0c38118260c2c60a43818682305a1adcc7d064a31fa1a4c1d506aa31a20eac35b07020d241a28341187230ec6198c271852308c60b81d518290e061a88c4886b70d3c62b435586aa0d441a68c4a86ab0d3c62c43519882000c621434f989e0c44628434d867e0d2461e433f86860cfc6164343868e0d0c60e434786960d1c607434b86960d347e28fc317d10d360058bf686970cf46024349867e0d14615433f86860cfc60d4343868e0d0c6064347868e0d247e18fc117cd0d260058bf4868f0cf46014345867e0d0460c433f86860cfc605434386860d147e08fbf17c90d160058bf286870cf46004341867e30241a083431f7a3eec5f0434380162fba1a0c33d17f90cfe19f83411f7e3ef45f1434180162fc219fcbff067b2c1c5fd400b96062fb2004c009174e002a19dc009174a002a19cc0091746002a19bc0091742002a19ac0091736002a003c00916fa002a002c005166a001a199c0051666001a192c0051662001a001c005165e001a000c001165a000a190c0011656000a188c0011652000a185c001164e000a184cb09160a2c82181cb0716062c7a180cb0516122c7217fcb03160e2c6a17ec00b1602002217cc00b15fe002217ac00b15fa0022179c00b15f60022177c00b15f20022169c00b15ee0022162c00b15ea002215dc00b15e6002215ac00b15e20022159c00b15de0022158c00b15d60022157cae700150a56572800a85272b84005428f95ae002a146cad500150a1e569800a84f329f4005427394f6002a138ca77001509ae4f7800a84d327ac0054261916e001a12ec8b5000d096e459800684b3220c00142559102000a114c87f0005089e43e8002842b21dc005421390ea002a108c771000d083e3b78006841b1db400341fd8ed6001a0fac769000d07ce3b3800683e31cec00141ef8e72000a0f6c737000507a6399800283cf1c4c00341e58dde000a0f1c6eb000d0786374800683bf1b9c00341dd8dca001a0edc6e3000d0766354800283af1a8400141d58d3e000a0e9c0070d3a00120e8c0070d3600120e7c0070d2e00120e6c0070d2a00120dac0070d2600120d9c0030d2200020d8c0030d1e00020d7c0030d1a00020d6c0030d1600020d5c0030d1200020d4c0030d0e00020d3c0090d06002a0d2c0090d02002a0d1c6770011067e3378008833b1914004419b8c8600220ccc5cf0011065e2e68008832b172c00441938b9200220c8c5c70011063e2e28008831b170c00441778a2a00220b4c5130011059e1c9800482cb0e440024163871e00120afc38d0009056e1c5800482b30e240024157870e00120aac3850009054e1c1800482a30e04002414f869e00020a5c34d000105161a5800082870d240004141868e000209fc345000104f61a1800082630cf4004411f8676002207dc339001103e619b800881e30ccc00440ef833e0012075c19d0009038e0cd800481bf066400240dd832e0012066c195000902e60c98004816f064400240b5831e0012059c18d000902c60ad8000815f056400040ad82ae0002055c155000102a60a88000814f053c00040798172001203bc0b7000901d605a800480e702cc002406f81620012036c0af000901ae056800480d302ac002406781520012032c0a70009018e03c800080c301dc000405f80ea000202ec06f0009010e0368004808301ac002403f80d2001201dc067000900e60328004806b0184002402f80be0012016c05d000900ae0178000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2394589482b949a29542e944079cc2101c7314829862210dc3ab48119b2a20446cb48279d5e264475848179b2a205c6cb4825865614340934823938e1abc4d788c70601207646c83af135d201e6e9832b1ba1200e6d18da51b2a365c6c48b7b1b011ff6730892f1cc51fee3fe8b0e87c70f8c58947eb81fe2d4c07e47e790aa21123f2c37d0a911f8e0c285468fc32c4c3edc3e716720f8a3e0c0a9014e0e2a3d3cb0f0c6a026c14b47a194a61cda3cfc4dd09e616841e647398a5e1ce41844207840e2c323cec32b161a16e402c838a8f2b060458647938a2e26ca3c4c1071672040a3c3cb0f01461c0631a82968d572c3c152829e8c8723242a1c6b111c512263bb877f06010cae1958b0c849b093c12682fe88bb190c58c43f787ee2c52224c7810f060c021f6c543162d0e0e2dc870086b70c2c35543498ea62c2a1a1cb13117a2944475434192ba256418041d782522d3c09741d5893a1264591410b9cc2105c73140e193622f544d6400b89121e1c0eb8341069e33c41a1844907da002c0ea834906b6334466983830216322c66180e118b9042e6328c7908ba322c661810b18d911766438c75190a326c6558cb319790fb61f68c9508ba046c653444988ba046c2248cab197e002c6694787867e346a244cd2d1a39110e19f8d18869f12242218351197e0d3c2248cac8887333c1a88cb319750d461a78ca9194e0e0c1a28c90869f0d141f68c96868b110c3c38789069e0d443c283448f130d1c63147878eb231ca3c2cc3100b630ca3becddf000e37823b9ce19000a386a3b8ce2711b238a23b7ceeb0a1a3ba23b6cb0b1eba298c7af476b9f12185c7c347699f520cec7d5444b9f6200247d9444987da326c2258759069231da1f6c4490ed20d1c1f647698eb231d219fcd0f067e2c443c28d108ecf383458b837f1c150a5e14b8b0e8ec7168418088cb13591d8602685368eb72c642ba85a1153d1d6663680a518dd1d5e043807a840710ac1ac847083ff2c645528aa712de15d205acb0d03fe02d4101475596261ae44e385e28e9f0c2419283028e7b2c6455987c515491cee1bb83ad06a51ce644788ea8e6724c4399473794862f4c51f47358e061fa2399c93506111096212892f16251cbe79e85511e7d1cae5078bc714211ca6213841d06051c9e58786db0e3b026c181443d96322a7c5eb8aa4872710f41c942a185422c3a389c06500d209fa384c07900e609fa302c60516311c16245815509211c061be853e8dff27cc4fa83008df71e9c585433d867a1df45884617956a185c58c46f5845e08c417f46f18a0200f408046ef90c22c2a2c6c5890b1a2c8a376c501060600f408446eb8c320aac14046e9846201ea373c2a7045e058414246e5919a234c180405b80b62c32371c0c701960bfa370c52d0a560bfa36fc94112960c2236ec2a7053d1b6e14b829d016e1b6615483028daf0bc418388448dab29444618a3e8da709fc5a282828da315245b285428d9f27644ef8b248bdb18b42f646cd825e0c2400285008d9725c438f89ac8d931ecc3db8b248d8b2c3458a866f0b6617bc1f881ff02a61b0e05a83028b4325c42d046c196221dd43ee88448d7f1f4c3e886bb91820c02357c96f118226ba354c71712e226ba34bc5ab0d2d1a9e42e88448d4b26644ca83088d472c4c479822711cd1a865b182048d3f2074592469d9186238a1fac3f516291a6e6a58d608d3336541568d968d2f0df41fe45d39586174a171c2e316211a56586820916ca14da0f7c5cf11c907a60f781e88d270c7409746918eea1a3e3a3873e8d1b3dc419b8f728d172ddc17146899d5e12847584687885a180a342cac3158e173a341cb4d02511a067428e968cff3bdc19a8ef88cdb3e4c336467b863a04a2315c62b162519e628d85fe8cef2e543034675900e2c3a339cb110e362122337cb150b660fd219cc3391f3919b619c8f9a8c8f26c445d8b148c8b231447146438c122dd42ff46419626097413088e08c7f25bc2ed42e596220b945b982e083fb2c2c42e81fc8c57240c47f88e483fb1dec58587a703fa1e92312c77b1485184e58a85b307ed17f630a82330c0917e630a86048be72c34104853716ca2c5a2f7cb0d0b6614da2f6c2330c15178e58988e31796238219ccf9706723e622f0c5ab162d177e52b88bd0ef629022edc7df0fba0c022ebc8c51361174e5638b248aeb1f6c3ec83008523061c14885748ba322ec2d341e983d21e92104c2091619173e494892b164915d62ba8b0e8b9b224c5588a0a8b972c443bd884a8b930b9458845c7976a2c4c3a383011172222c47142e185c22c422e2c9710fb61c5c37945c38a8a2e142a345a792ce276c4da45a192de0c022cec8bd14810fe61fc8b148b331f5458c42eb96220c7417545758faa15d22cbc2eb16211646585885d0ef616422cac6031631164658586b914ae1e922c7c39d072e0bfa2c5cb15061214bc45089228b0f2c340c285ad071514561d385148aeb2c3c56487fc8ad7061429f4561956e2a8229ec22d05d514ee1758b7905c914e624f849b060514de1018b0c8a6b21944348b248a632a9458c452f925a249c184452993ae27745924517938226e4592451587420bfa289cb0f0c52027414b4501826604d418144fb8c5a17fa27ac447088a0bfa219c43708660bfa274c4ed010a03fa272c43b0872) (ReplayFast.packedGroup 6 0x128c3c28d628947117c25b8d4c88bf0cfc2518d38870b0c4400984e507090cfe22f833f1a49109e0de8b1103861f9c5854055803a006c06186f08063003c006830b00aa163c018407b8622031c042824500f510762138933127610743a74669864227e43ee86908523029419582908ccf21cc388463d94e61d922e0cadd14dd167e56e8a268a232b743de433195b61eea0b9c33102e50d9e2888366899317042cf416f8c7a05ba197c669065d0b2633482c8831719a40c543638cce0d8a1a2c34509910e061a28cb707021db4665445f868a117c3b48cb88d1b1a343b549438d1a250a49fc93f1285274679c8f4c93333cec7a549959e723d2a4c8cf131e4d263e7898f24931b3b5426d498b9d563b0a4c4cead1d81261e7558ec0930b3a1474c49839cba39ca4b6ce5f1ce5255e72f8e7492ab131c723438d9b7a0e324a7cdbf071925366c98da6929736446d349499b2636a24a3cd691af5002e0058d58899332dc22f434589920d1464944c9991e3292225cfa1089512ae7cf844a88873e847d243d39f3e3e921a7c34f1a81002e1a7800b1a850d461e98d26869f251c22184c909560d441a78cee928f0f4c695494587a634a2225cfa308950ce67ca83388ed73e143b549439f061daa41dcf81107525067bf883a8d1b3d6c346493f9eb21a323accf570eb124f67aa87588e173d4c38549359e2e1dbe4988f0889b73b9c26d44d79dca135a33fcee30cfe1dbc778467f8cfe3bfa498c92512623b743b78eec926319fc77d49259d8e248e75989219d3a247e744891d9cf6246e73288079c9e1dce3b38e38898f382426344bb9c0e12ea253ce05094d1dc670084a48ecf132c3b887731bfe1d9c70747738ee638723b8c7711c550e366e7838c88c7373423144219b9610823becdc707b1132e48b84cb0efa37144038dd48efb1df46f149179b5e243e6cc890d9b06242e6b689079abe1e166a484b79a6a128e19f8d2088bf33241c0433f8eda0cfc25b84a319ce331c22f433f867e344a3b6ccb50ed3323c651434798460d1a26fcc21068d112e26f844b0ed23eba225c44b1f6d137e26f876d0ed23eb23b6c44b1f691a363468f6f0eda3d92346c68d1ef11d663ac8f6d0eda3d8a3acc68d1eed1c2e3858f6b0eda3d82385c68d1ee9136e26d876f1de9136e33f8f0289af135c3b78ef289af19fc78044d589aa1dbc77744d58cfe3bf2263c4c709aa1d9c70b44d58ee63892263c7711c6512ee25d84c70ece3852263c7731c4512ee3b88e30894f129c25d87671c2512ee3b98e20894f1dc471744a5894a129c3b38e10894f1dcc70f44a58ee238b21c6c38d094a201c6ee44a58efa37aa231c4db08c6201c6ed44638efa37a2210c4d70842201c6ec44218efa379a1ecc4d507b2201c6eb43d98efa37921e9c3d3098e0d4467584a687a70cfc68b4381870212ec252846319d10e0619f8d14868f10843ac834707b20e041e987848a43148458b46f793f21d243e6873e8d9b029438586cc8db71b6c58746e986220274374415d864206e40bf815c8de70c4437b86f286770cec56f49038622020c03d459d94ae16723f2cb170c4e1f9239dc0010e751eae18880bd013a01ea3a9cb0b14a61d4c3d5468f86421a3a36ec3110dd11a8e58781790db9096612c86a28b8b0c442e243a987460e6c1d483c1162921be195886e865b0cac196453d96220bc429e46bd96322acc4fb8aa08c83097458982610d7a1902249c491170a124a3abc0d30622027c21782390ead23d60208035025d23ce0338077091d181e24a8b4f091d0b9e58882e316d20b9a301cb190c0e2e643014609963218245bc860283d307a458546838d0604b205dc325017517fe2ff8b1890f7182458c453f8a7e2c5a402c805161d20064008b0e8fff1ffc5874007800e21ea3d6c7ad16152216000888491d7246c58a4671867619c2424c849162121164228b108313061c583818886a700041a9470f814a2c2438748e991d62c4a473c8e9162523964928b1491c7248c58a48e18642057228cc3350a31237e188807a87bf0f7c58948dd861600c2102c20516190f761ee8b12872b00141ca48db8a822c5a2a4c549162d151e2a38b168a8b151458b41a186660682100c201161901c600180708ebf061c584875e8e7f0c8439f429b85362c3a14ec29d161d0a6614c8b0e853f0a7c58743f387e62c521f3c3e716250f961f28b1287c30f8458947a98f522c2a3d1c7a3161522de3d58b0a916b238458947a58f4a2c2a459c8e3162522c619d8ade915f239c58943fb87f62c521f8c3f1162922b65528b188013002457448ab953e2c62425c84b162122a65538b1891432a8c58c489f95422c62300c6011631220e1738b1085d30ba4588453b8a762c42423c3110de5210e4238b108cfb210c5884553801219f22a6c54d0aa62c8a35ecbcd11cd120e52f8617141501160228b130d7a2c2a1a8c48306a23334662813b19850d466598350910308b418c82ec8d4b3abc3528eb090ff2c4442e86c090fb127424c821d04422c8a43cc9c30e360f3243bc3ad07660bfa43acb170c6a2c5c0c2838290d3036406a82fe90c72c340dc817f0715216e4d68bcd1365214e1918053024920f6004865b0cf91e163c28c3486a30d4465d476b8ed63e3241dc76b1f150d1e1a38c608eb31d646384839961e028c1918296905b))) (q (q (ReplayFast.packedGroup 6 0x132c73e433f868e2b3c19f46f1959e0d1c3784bed868e2b3c3488db089472b3c1a384a288bf2b3c1a3845e82372b3c1a3811a928f002c4a3493f950a24fa346ca850d19250e54289428eb32a143ac493d950a24f24c8cb371321263e59b898e89af2a9c26b44db954e3b5c26d4631966e3c3a2d4cb371e210c9e31885a90a0a0c9c32c855297d72c4418c853c97d306dc0dd82fe97cf13845744be5962e2f8e0c2829e97c307140e382fe97af1a646d1437f86fe2c5a5e9c5ad03020e2a5e7c0c302552f360ad830297972c2c3d68bb50df508261008b6b04111076730841d1cc52f262708bc7806e03fa5ddcd950586365a5d5c7d50b952ea65898405007a0f925d3c39f074a0bfa5d2cb190faa2b244554ba38faa2c3a5d0cb1105e20b9a1c0ce870d120e025cdcb0f0c6a061414c4b9986921d441424b97962206f45cac31705d12e2658586ad1707219c3d24b7d9e7a2cb479f4b7996220c64060888296ef0d1c5678d3309452dce4f888a896df0f845b3c40108062c8a5b2c9db136d2d86271837307f52d7e4638b45937e26ba080c101168a04125aec08905520a125adcb0d062e2d660c2820696af101c59ace551c6a38fa45fcd450f662c2a3ffc339128219b459a47fb8ffe2eec3fd48b9917222fc1804b4994ae2a7a5a1c0cf05e219841734b418ab62c5a59dca5114892ce65588b33911a282a005cacf1a3a2ccc0054b379e0a27fc7834acf99c60d246724a85962e2a145864aa395462b3c5894b359f4e112a599c351069d096e58986b10c86096c4164b31962e0df4597c5ab0a7d012e025803311b90e0e1c18b16965b288450f83088b7716ec2d68a409657139c2788b22965306f40df8a3e964f16ec2d68a4496430dd424d8606963f331409d8cc2963b2c4c44888e904c2282258dc4dd09a52c264458a0a960f034406789ae960727c45544b01959218dc24a40498066012446e4aff962206f418e82e495fb20b412d88b2812b0de41a9407d812a01f257dc53f0a8e0dd407583028e732c4c297873895f32c4c2978309112223a20a6c14d11d12bde206830295432c4418b8aa095eb35141118d4695e7365440d8d9695e334cc3b343819d1e0d167518eb882370d1408d838089bf011435c80fe868f137c022834695df38fc72a4aed9a8a1ec46a34aeb9e7a288479f4ae9820600e407f44ad9d5e12b475843ed962e0fb45c185468e972c2c3a587b1116d2b9e78e8f3095cb35ac6b94ae3863a17223a0c4890e812b866ca881f1b2d2b7e52b8a3e95bb0dec29f4adb8b762c32122c3b107560bfa121c243048a0bfa56cc23704720bfa56bc09701752b560268200959f37ec44a8dfc8c7318e458b4aa79db213cc76d47418e821cfa404c809154d223e5678b168e730c2439c888f029b2eb44734147998a330c0a3814d06052b4e39f8300959f0dec3684ab9863e16de2db8552956b0c740924aa7901e2c92552cea71d7901f603e88de954737ec1af8dfc954306f417041df8f4a077c45b4a9f891228fa549c4b106052a167b385bb1ed12a06451888b13e62212406c80d061129fe18f8b2294fb35cc6c44a7b8f6a1e8a1a1cb130a5e0c24448834294f31be442342118d6e20b40f186fa83eb08440fa880494ef224c53ac8b303c223a2539cb19047629c630a860094df2c4c35c8a5f116529560cc8b2292732c3c31a8185107124de49c89371649292e42a8a499452213251dc29b16c60a72004ca69001128e63ef8a29144e176a51ac1c5038e0e4a40ccb190c5a1172409c52f1032204a519cb190c5a17f2518c67d176e212244ec241047e247a0bccb0f054e05e41504887910e22744424a2f89fe030c2694a2b862e0bb2514c7790eea0c023cdc7990f36282a513c6b106b527fe4ff8b190a4f149c58b4a2593e211743138b16924b060447040c9888203244924a1b961e0aa404d829a940b0d34500ca63161527be3ba868e84bb284412e8a0a93db222c44247398e722c4a4f5c03b0082041210bc217043a14e24f4c2ff0dea0572290c5210a36279e559889e93cb2d2c23742a1961e0a7c5a882a08d432c34350853693c7185430b889e93bb1dec5298a4693ab0d641a949d386f60d4a2fec5fd16310926125824905fd2726292852305fd24d606d84ff09a524c63bd8a570e6d1b463688b16924b028404186dc8f431dec3d0492396322ac44f8889e924300dc0e088dc9217229458b85ad0a3e242a48fc3b5076e0bfa48ecbab008a13bc04780fe923727dc4fc83009027173c409852e922f27dc487c8a3110913be27789c9162524360838b470201242e58b8635030614fa483c08b020521ce78c8f2c89ab3c2c76f84d4900f3ad476447e79d163a923dece8b1d3d1eee7338e7c87b30f6472847859c7639423bece3b1cad1dc63be87708ee7366c6d8476f9b3636da3b6cd6f1b091dae6b78d8a8947128c6b047699a4634f219fc33f1a6d1d9e6918d368ecb1d947a089351e551d963b289351e5d1d963b3876512623c323b3c76f1e351d963b284d5124a3b823b2c76512463b2a3b2c74f12423ada3a7c711123e3a82388c711123a3a32388c4cb123639fa265c4a5100e39a2252c3d90ee6394a1ecc71107b212942658e028e231d9c71e43d98de20f6448b8dc88de31a444878db28d2312dc4868d9c896f12dc4858d86896f12dc4838d70896f) (ReplayFast.packedGroup 6 0x2c545b3839b07dd1d862768470877306b40d483b916211c8e149895b1586174c58b87930f3a276458a46a1811e15742358b13112a0d92339c8e118322c32337c0590cdd159e27789ae8abb13b4239846d112e0d92240c1a9031223444d6850d08f3028c24843ef96260d245068a11112e28043ed43cb962a2c3402885b307ea01742f743c5866e2c3a1decb2d00060c0a1ddcc1916190ee642a8a291089087610e8b0c86cb28345da8a1286c714040eb433782c20a9c369432d830214fa0c5c03d020102b60c580ac851316940ea426995662aa20c5cb0d0b5a2c5a0c4c3c113b6047e468876281cb0f3458a40ad81ca023c190865d0cbe2c4432486530bb217c42f285f70bea02b42bf8b0b0aba14e408f855d0a7202b446c8b1103120f2c1e3839b17ee2c544ad89bf10f221844d74189815a2c2c2ae853909360c84588818918221c6c39187210e3e04d4190830111b2005c0078a5f11162fc41bf8481020a0114016803f115e22cc4df8bf706c20d8c1dd83b90a1223dc1f941898aba14e409a80ad1616157423c85390936236400b800f0642062458588d908f6062c053853e8317127424d855d002e0c8458888e10ace1d84612827f04fa26bc4d680fb051613bc13489bf138a07545878bf7066e1f5444a836114620d94157886b05922c9441082c68313062452f8b11014e0d241968a3115362a3454e85cd141626bc277889517ed062647085670ec2309413f89af135a13bc4df850d17ee122c44a836106ca0d8c0c583bb07720df41f78127051205240c4411f96260e6c58a88a7023e217461283cd10f213bc5fb83c5077a21f401780410ce61f543508b0e90fb27b443e8b0c93db01c40268b0c823f2c4445384ed007a04d407e8b0d0292013429b811f04420752240c4ef096a26d447488f1162a013c20b83f2865b0cac1968035071511e629c88d91622259c23c847d0902229c1d4448196260cbc4f6848108f21c8c09a8389025a2cf458649ed878226bc58a84ef009e0fcc01f84130fd60bec0ea48a78e362186391813502b908ae4fb822a85372c3c14f8b4d05351d4e5868205167a081a2aecc1d11c203345868205167a081a197c71b138e26ba115c8c113d9057601e84ed020903e6453853e81e313b458940ad815a06e458640ad815a03e458588e11622057442a886101ba0d2429c8a53045627c45468a9d01e2282c0ea855d118a173444a89af09de2fd2115ca3106560cb401a87c082bb2c443bd849b108a210c3ea80f106560cb40ea80cd0e4e08ac3a940f996220574585885501f105760538b1104fa1bbc58580f9814e2c443bd88450faa2c3c0ae8b0c815b03e405380ad18122c5a07cc0f903722c3207cc8e116162c4424d80f918460cb419780cd03aa14e41108b0c98472c445d588391619308652b8a468acf029c588856510aa2c2a2b2c30704f91576589842309da12be01e83e081f3215443084af0e420c8438f830111aa1c6c39188610f12040c4868b1309de011444580f8895f037428040f994ae22ca072c08f0cba197c58886490ca617642f885e50bee159c2b2855d16160394470849d095e069c078832f14621c8c5ff8c21019a03e429c803503ad30861038315161912be0ea81910a8d0cbe196821716190cb6195820681e31f2c3ea8b0f0d560a940788280832b00ec01682048327218442e803d01f90526588832b06462e8c51840e59616005c1908b11014e03945858b110f96307429c814916220c845308ab30ea230843b04149962616240a440e584fe09f40ce80b70dde03ec0728c110e361c8c390871f060212bc6118b1281cb309461381d5032a06440c9858910b6143429c849b01ca013458640e587ea0f3427789bf17ee22541b0850106ca01c419780e503ae04b4341832d08f61b42613cb130b120752612cb11153a16843bc8844984723045f881d503220dfc2a444af8b1216342768bff095e041401e830298431c8438f8b098602246c584476196221f2c60e87611461307e27789bf08d127ae38d872313d530760ba8b0c98371c6c3918135020d30660c08b168ec32c341958b170f2a2f4c103853f006a0554181421d809a0c8c1c5414983aa052410e8b110e46306210ecb1114620cac586821d0ec130660ea8c19009a2c3260cc1d7062a2c3260bcb1507ee2cfc1fd4c15806a081a339c673065614da609c08d08d9019e0948067024930260078013181227244704c118e421682607cc0707121c141814c0d9c962c547358e6d0ffa38dc3c24c0b8c5218ec4564c0983022c32603c133013204aa602c429019e13f458d49e58a12028c245420388560d644f28202980722ec4e389b081bb09f406e828098032c4c1ae83e697ff04dc09c8b2297fb10ac1bd89d497f7059c1814bf996161d4452987a49717137427684f3136a22ec58943dd96260f745c583e497ef119c5c9846897eb10b45f9c61508d112d6277850d096a26d208fc11f01e214da5f8c91b13d92fbe1af8b129173225445c8884931b2a9c4c644d5966e2a9c26a467f954e19fa4a2cacf12891dc65518770894f2a8c2534691959e0d1c3488db689772a8c25d4955954625521a8cacf06a10d3e567834e8e230d1c5518acf0e223a7a252cacf15460d1c25243d9868e2b3c55183d8896f2b3c1a384b68e9f0d1c5518acf0e9d132e1a38acf1546)) (q (ReplayFast.packedGroup 6 0x3b4426b4c6380ae2372630c0370209317e58c88d718bb0d544554c5b9392025262ccb1314ae1ae44594c5793e22ac445446ad808a1ab40824c55819e0422629cb0b0d5a2fe23a4c7490e7d314611d8c4f85e20a02626c7c50bc11a4e02986929897140c26945bf961a01642df8537044a087c59140d781a6035c17f4c49912629ba623c12b167a04b24c6c98d131d31164628b12988705bc0e5412f82562cfc097406580ca01a41404c4181121e221b0c35f06c130fe75c8c3d8c623b3433f4c3b9622008400c8843108a0cac5e086db012e2c3a61cc85d185130de15c8b229477008400c8b0f0db2025c51d4c35942e3cfa40ec39b182a2072619cd45044a351a618c0590cf52ec651d8b0e80e701cc03c828080db01b403a8280904b2ec44124c2f9626236446783e716ce2c523e9c7d30fa20c02616c97712f2282a615c20f06112b5e010801f00321b6456b4abb957622c2377cb110dde30a64218bc11089309e4678bb2984b393448a8e4a98471bfc446888497232c543fe8b12900f39845c88e62882b104420a8b22884b109420a8b1489ab201c26a4c1d8a120164096429d9622210c422832b17820a7235dc8c70d752ec602c8b0c96a72c340de8b528f872c4433e8bb110951c5e38b86f90f861c3260cc1630605305e5878d7f102236246cf4b8396161ae45c14b85962e16b42a28b85114930564df8b12976726d45d989ac98130d5446a888495af140456b46d9854e1b625f8c4351703185430548218a7e055c2a3474d8e9a282a301cb190c5208cc301479d92ca25a4180470d92d21c3442347958f2a1e7240bcd951b2e205c4108b24887310e41ac839701292d5609b81390a9a1402401cda5100635fc6c442e185d22d541704b45962a0fdc5c083f494bb256c5a24a2d8a3a274a501c2ff0dc623723c3c6ad06b51d865798ae106111c8e2ab8b22891f13bc4e383dc87c7034c1e2411f823e26b21f0cb1307c62dfc1f04043807e010c07e43bb877626ca240c0e912190f1604f88de81d302f405f82fe815b0c8432f8b110be2179452e80ad153a304439140ad93e217d42fb85e50be2176432f865d162202b4074876114ba12042fa85e50be2176432f8b11015a2974053832116622c5424787210e3e0f141f78300891f2c443ea872289032c3c2408349014e25d419087210e3e0f1418083ef162a123c4428a2d141512065f8878716222fc41908b0f09020d24501835f0ade2ce42ed87228f0f1e1c190848106562c441f785db18111e1e58b80a70f0d30265188b0a97e3029c5988b14969b0dc41ca4b478b523c8252ec5f70be22c343ed8b1690fb0df43034761815a197432f8b110bb217c42f285f5162629745a3887d169a1d84585834901522c445188a5f0656282c2e68a8b0ade216c2868a5902c226bc1e688d9162a2c341e585b3060605440ac8c1696a716cc1c54a5b90b2296c4584b4d8be217dc58b87db161921f65a385e50be219742fb8a9910b62d345e8887d162a029c5984b4d968e197454c85f50bb202b452c89ae90fb21f458b4b478cbe2c4438f83210e420c0446085f50bca17c42ec80ad078a30444fb83ef110a2c542478795162d297654d87d5153a2c3c52c8a010e420f142ed88c107de221458a848f03062c5a52cc08f0f25280635789af118e176a4f6c35d060525d65588672924b2dfc23643bb935e0f3428683ba91ef2c5c2d6853e914b2c5c2d68546912f156458b48958e421c7c180487d8fb62c32430c12516a6049a3edc1b912491e4e27789bf08d90ee6588872107711d861af88930add03a64f880e88e472c3405380a916222c5c2d685470a7e037c0ab8303161628c41958c150f811aae052884681d317d42f280ad0cbe2c4419080e918221c8438f83010be217641e283ef162a1aac46a88848d57123c3ca8b168d431f542f0cac91551123e24785e101f1123e1bf860687df232c44288a3114a181a1e2c72106421c7c180835f111a15ba109c4911702123a074c0e904260d7c1b28b0a86bf0d7c44a8b12877723641e542138be217dc1dd8b0b0bea1764056856f01d21a8405380a901d20c8432e82130b4202b432f8b110bb217942fb85f50ec20f141a48365142222344498a5914ba176c1808aa914620cac1f7886b0e450fbe14b80a5108e25d44d783cd11b22c5427183ee8d432c4c44983648adf11c45a3846a87770eec47081b916190f1632f8b110bb217c42f285f7078a30742b7885502c2211419e88e08adf058436980b701de151c2b788e0878b1f2c3ea83c481d3197410980ad0cbe17642fb85f5151a2ac419085a1162219cc589885b0a1a1aac5a3879f08d62c5444a8ab3161628c41958a5f141e0d2413e80e901ea1a8409446ab811e11b2350c0591619084e056865d0bb217d41098a8b0d422ac410946a18ce62c4c46389af09de023c236467389da023c236455d962228a435342138cbe2c4410987cb07722c2a109c1ad035202b432e865f1622192432985e50bee17d42ec85f1042602b432e85d90bea2a740478b0b0aba2c4c5af88c70ace11b2109cb0b146228a4422821310be1a844ad8aa90d5619cc4ad8aa9162228c419580a9014e0d241338a11053e296439146738ce606e458646ab8d42256c5af8b1310be1bbc109832b064209f414080a9014e0d245088a590e462c3c35584810556) (ReplayFast.packedGroup 6 0x350630b808f17ed34fe6d08d6b0ed9339e0478ce69a7b00b41fe4d3994a61dec51f4d379856236a69acb1912b6248a66bc63519ad34c646789b089471f5c6458d1d09451dbe3b784209a5f011407e4c7196322acc6384d2d94a6290a695c43112b611ba694ca5113e228fa693c8a117be32fa692c1671a4703bc1814041816e081a017c02f00821a52690c5070aa5347e52e8b129a37189c31a8ba31631200e72588071c9919be58b8f8f0c6e3e42161cd8f100508663378b14842f085c10c81d4857f0b0c15f830297af198442247d79ab608d46ae423d961e36046c68bd6846b08f458887d7046a2c3a68cc0410605345e5a38f349a2b232c46883009a2701141ef4d118a7211aa1f4c4ed07d11dce3b9877080f70284217807a87d300f41f44d0f8f7a1352686c04101f9342e29c842d08e5342618b8b109a0f322c6598b1f08bd3236180879d11091fbe3f78c8b991603146464ad18cfe3962461c8c311920c022fec62d085a18542ca8b9f0bf9284e5288a12959b1f1c3e483008fdf32cc08d470f962a0dc428383fa8ccf2c5c4e4837d06590a363c0873e83cf079c3f7828d0e1e2b343338ad08b8b029405185c5161d27961be863513c9341624f809909251ca673087291cc5340e051848c9a0310846cf8db4897b031427784bd079933fe21582fe99fb038c1814b93885a33ea246c48b172612325dfcbbf115533ee29c8b21092202641814421997210823b8ccb90ee1118e65c8462929f32e44a7438d99720e32252ccb909490f6665c83d8899732e42654bbf977e22a267cc3030a720d74237436d86da0d4a06cc0d900a6237235fcb1706fa1f9405c853e8bc3231c35f406392ce178202fc05f00c60a5a67bc0b7060533d60c388f7161933ce24a806b091533c631386371159158658c895b0ac11d264fa874899df0904223809f1205209e4138e9a95cb368c401881115c933b64fa87a099d701640eb4ce996321f5456388a099cf185c559827c9857225c5a083028f6b35143da8d469277398449d8e62877b2d041de4a6183be30ac45b45938b2629845894bad937e22ec4da410b9cc2398c0858af6940328043ee88948f5b1eb45d688b699cb214442f8b2499c706ac0d48721031131060028308877b225c1de406d80da3102670cb17165e16ac66fc0b90a91337618380dc95af022456b4b2f965e2c5a66dc9f90d1d336658a84e30c25335e58b818511ed0aae15582a51645335605986d2812f025c0974b3f962a0fec59f83f699a71f343e783008dbf398436f8e6299a32c542dc8ccf80b20fc2666c1331881332e661873e9993231452e4cc78e3e1122660ccc1162d331656d855f1485330e0c38b0d162e16e429f43bf919e0efa660c5b9178932fe21888aa997b294c5854cbb961a0c5c0de8586901f2c644f88c869003203c4004cb99b860c1c6e0434f869e34cc69d4cb79cf210c473b4adb95b62c5a569c91b15a532d630b8ab108d907c613e80fb04fd07960f281f106011036497840d162932c630b85d5115932be5b8827a995b2c4c457891d11d132ae4f889e28acf13742b34ca982a205542374ca782ce057c2374ca5937e13bc3c9815b08d10dbe1b7835299472c2c42a8bf8978b2c5c314856a870b03a41c24a0d941a2f145084c9f962a016428183f0993b0c0c36c808d193701b40398065017532665228bb91479325e33181bd05d9325627f8388992700bc020820099233a9c79a8ebd18ca2d1a345cb110d161722444c88906822212359ceb91d76209c74d87bc85c72c4417886e305c5076e58586b303b5323e047827c83b7076c5e54c8996220bc406782e296973d0c3ac428385062d2c1424c8792b62a7a110cb1101b62bfa10cc219044214e2642cd95057e365a641c46f169611c2338c61b0ce12dee46a88d70ae92a7e5588b6e8a4f2c5c3138527070525365298a9e929325344a48d951b2e36346c08b7b1afd32065598a0a98ff235c51f4c2f85e208ec176428f94160a3c5074b6f9632227c5e188a89323031442242898b620a224c7cb130b1a2dba2d4c8c5185d136e26d85a8894f136c4c744218842129a1a7c34f1aa916a62d489908c6316a479144c78c623ad476744bb89762a8c2638e4895f712ec722467f8976390a318c67f0c61135e76984d681a3225458880d1063a1722362cafb162d0f2e1e586c498b7005462d4c238362308a5f7c1b313f61b9445c8bef110931a609a80e9020928ae33182f1019e06f45154a2593fe28925f2c4ef18d119ce30b867292eb185c4ba4149863a052235ecb190f961af231ccac9161e18e45f24bab97562c425b9cb7316312f4e0dc8bd298fb050409e845309292a064618a80922f25ac48b46dd885e1f5436e80a1161d1b763ea8b0f010e1b72490c3a71241190e3218b128fc72c5c31487e2870b00341c24095875a025221cc523087131ee1d0851d17f908ae4b7822a8e473cf479f872f0e450b861708b108fb7147c3ed420984122c3241ec5b1063e20f2518ca311621150658b815302ca1502582c7c70e8a1dd439f489986be2c1444c48bf917e351a3b4c9450ed11fee3fd8b0e98f3235c46a830095fb295c57e4c779562097263acac9114131ce28e851f05fd31c63e5889e98df1b841a94c6d95622c62635c51b162d31a64df89c318c22c4a633c8931625025628e809498cb)))) (q (q (q (ReplayFast.packedGroup 6 0x2cfa70fc13d05fd387658b86bf0a120df443083fd0132138a70dc92105fd38662848d649c2f01442028b449c2b06e417f4461875e19740618461087e13f42694e13837a0c74617499185be26426cfc71b1089187e6cf846284bf09dc12f85948c1f183c30f4de98cfe37a2708c4491819383e0398302992f2b6464b4e0d9942341a705ce6f101938263fe8e3698cf319c45948ed912623b2703cb151c961ff46ac4cb9874632e2702c10b064a1b7a701cb151c9a101c6e942e395b20b8a700c76100060afa249c09f0925110e221844a9bff23145204dfd90ae132a6fdc4ad09a937e641a83cc97e308cc5f84df7885a29ca625c0c318951eae57d8e588497092c3d54baf89ea0f1233acbaf0ce937d638f86fe88f318b423c45f9847617e2487c9db19c61b2c48d890f060137ce0628ccc89571efc40587e887a70f4c2554dbb817a248437045f9885a17e2031cab100c5305e60b8d9294e329c45ce8dba9be32e743004def8732312a6f6c9f3121d37ae08d87669bd339646e0ce6f1a9136ee21a85f88e8718540478280851b27d43e887430eba0a326b3c0bd0fad357621681d5092135464ed8bac9a7f35ac6b9876b1a7d2d967548ebc90d322545b2485390d2214a3b8cd6b096e1dcc6a1877080132b2c00446038c2a180a20fc2ab083e37020c1c1830535144e58783230a2530265648b0289d310e427482fe8ccf004c0078666870b004c00a8384911323040d98888929f06b40d88c088977253c25d438d871a12ea4aac94f12a926161c6895488870ce422143d386720f4a406c80d1309352e4068e949a932034749434f869e352a231cdbb08c5349e6a88d488c6f18dc58b49358cc224d24a9c77b1ab91a1e3438b18921f254c4874cd799ae2c5a692cd27163117f62fe8b18984706b46114c87990e2c625f7c1b117dd22e60d881b3117128ae1168a2a99df02fc6b340bd817a33ba662ccbd1989170e2e18b1697a72f4c586416b869205aa0f2c0791a4907660ec81e496cb26fc5b24d6d97fe35b45914bcf97fe2f3a4a3c0830f550dae1b5835290e3140409446e9810e1ba203fc09300fd21be438886e8ee3251c3b84de7811a02ea6f2c29700d20a7a6f1cd9f0edd37066e086d89bc31cac348c34904f9108634884209bbf29444498a0a9bbb18b46a94c2793b6309a607c69b0ed5135e4df88c51369011e6038c0f03ae0c0c04f804705fd0d161a284d6948b291451e4d4d9cda3532522ca510f021e0c4618a449bb70cac4254c198e3e31e224acc190929361e1be8d86967723144f88b3a9bb314242234dd7937227644da42d185a219f25cacb9516193756051832310c130364678a3c927718c479a49339cc2398c49d89328c3f187c2ca48079a9a201c6064dd39caa371269fcd3f0d32367a6e8c5f70bb209f2522c6ff1489373e4df88c5135d122e27f848a95472c643138aa29b9b2ffc0804db99b72118a6e5cf3d18563cfa60cccf300ba30626a7cd4f1a9128f65208bdd147937261ff8c00953f2c644f88a9e98b7163c62d4447888e122a343c6150d0d371e04d82a298b713d462d82fe9b8b39ac6a643c986460f22383c0c519911bce38386f29b8726fc44a83cc9b8310641554dbf847e090417f4dbd80d201e41094db78a1a130c4da4beb962203045f54db597520c0a1cac3ff0729122e04f848a85332dc414c4db38d3635d26d8cbb11b5f1c1436c483b8d361db238ec5390e3919b641d866c9b53390472a4da79d4636967358d4d1d1d36764498a129b370afc00287609a7f35d46bf8c171b1234fa6cccea3187d1c7624a849106e21c726c9cdb5084101fe03f88de97f712546798bfa9b232c6466985609b17028c4294d8799e6138a378c6f10ee11ad635a882c9b0b3cf45968f3e9b0722541df4d7d93e227726bdc445145935c604c8c469243014c05f89209adf1dec6104d6d862a04a23ebc7d705fd35a600088949acf00dc0184d65814621826b1c03711b9358644a89ae9abf276c46789b49103030417888809abb08d411d867c8f7726fc46289b687b30f6425287bb1ab7101c71a4d598f0a1eea49ac43f09c224d26abc8c5148d3556588877b0f9621126a9c1790e4d24de73089371cc532e621f84e1145d32de1168b0e984322f461044fb887e13ea645cb110ef621125f6cbff03ad2e5e11a824710892dde12685fe959f1124567490f911a243a553c995168e2a9a3ffc7590ffd2d2e588822d172d01de03b8302966f12b418184a99d5e12a47584acf94a222f45234aa79e6a3c747a38f3116961ffa31dc63b0c5222a215fcd95057e365a551c43f08b929c658c843514e12a16192830892830f643dd493392660c223ebc4f50e751d964a0866c8e171f5c6458b76868f32dc3eb8c8b19722a145678b37154e2a8c1a387650e151eee65b87ba8d23322c3eb8690930b32dc4c24681996e1a02388ccb719161f5c65c871087b3322c3eb83d8896f322c3eb84b68e9f32dc3eb8c8b19721d3a19fcc8b067d1bc664587d70de1251e64587d717d9117e645845e8237322c08d469b8fae1a6a337c7d7128d002e3eb800b1ad235f219cc66f067119b6337866c9a9b32dc7404d4b8fae359a6a4c7d71ac9203665b8e829017202c40644cb8e362132252c7d7196e322c25287bb1006132a3ffc66f12861ffa6a1c6991afd2cb661583251659) (ReplayFast.packedGroup 6 0x347a749c03701d213b44e18be518d21404746c35d1a15386e05e8e1a9ccb399458c495f92b6257c58c4e8b961a16cc02c8862904b20944244e89970e0fca742cb13112619165898a510c893a0e58c862713921822709c8d718f21bfc7094e818a561cea73fc08d00e611ca73ecbe918c5363e46289b101161e4a492c92508d508f66b9823d1b1e2b9273dc01f0032026429c849080df01e4037846a9a5b0cf469642cb860e08d416588449cf310ac1bd86069cef127c04c8133017539d632f88a09ce702245864e6f8c6a125a736c6c50ea539ae5fd86d09cd32c5c1bd851d19ad377658c895b113d35c626e8c4a9acf294c51f4d43826635c269fc2ff123e0362633ccb3163e0cfa40ac81510252e3e71a8e0687f32c541f98b8f07f1308e58c85a1113d021e00684e5010e237a57acd451a8e2c3457a8ddc982b02cc066875296f31f54455468381d22434183850900b230c43418ba2957710c424d856e94ef14e42b7481d8912291a3c8c23517411e3e58882f1045a2de23b7c3cd136a232c44a469b994232cc58f8770896f270455d44218fde251469d8d4f0ece1a6c69f8d6b096e10846a1876e8e9b230c6118300888f1e443c788b281132bc41cd8b13075e23640448a5d163220744a880e10a1a16cc58b84610c4e0df422388768dbb2c4c52f8c668113031438f872101122c5c578851b0a3e2c6443b895b0dba2bda044caf1075e02244ad8c15073623642d9874c91fb027c43b474d962e143402c87210e3e2c4c4df85cd1562224c52f891b14ee22541b2874d029a08ac130830911fa0dfc19283f3082e05ec5a0854481132bc404483b31ace2c62733c1330a02105c1b983f29acf16cc2308d669ccb18a42ca4af796322ac457b4e6386aa35ba72fcb0f030a1c0257bc91b113d257e4af895b1c55105e20b8af69bb714041818093025d35464a88d50956b397c10c4125956a04923a5c74b0a6d30c602c8c311bb604a21fac3f51cbf054c1f841ef962622f40f74d9f90ba367a208c32b0821397605f88dc9caf297c58946399632227c45482350c712bc65788e19161e2c644ad8a9e9ca7176c44f4dbb8d02261a578caf1011216cc4908dbb017a11843eb4e518652154a727c615011e13b4272847292ef25e44bb836495e32c4c44985b300b2142458b837d15e1392658c88a114620cac31c440f8db2103c15548c790be231a53fc8550ea222da187c30f14fd08461088b1290c70c8c4314caf93b60fc260ac8d9073630544da4c49860e32ba53bca771625273e58989cf18922c4a723c37306052e265c483008b1b2d9c2c683e69c7329845084089811238e44ff8c871c322c3a71cc8751c71326e36c8c9b060538e65878e3901122a7a71cc08912b62c622e6ca5f0e8e27e42e64e3386462c3a63acb190faa31d2714cb17030a22926eec21b06052f9e0af8ddc84cb1b641328be69c2b01441fa49cd94a627c450548c7939a231a2a8c5570aa22c8a6eec15111b532be65785649adb057c0a88d6c918f2abc45845439626231c2a14c5798ae2c626e6c0df04f535b658b81850a8904966ed812499bb33744254bd58a12016442a85b3109626441958861013e183c4384bc1949a291a578cb13137e15724c7c1bd1095256619185868c1f070470a455d96260fc41fe88bb125e0532226c0b901d61d4a0a6c14d162510460c3838a87a321542b2439190aa212a0bbcd6d17fe05dc08042bd85820af41814089889a01641c8835f0b6638e4329865d173e192404488d9073638a45898a5f137e23a428480bd10ee0c845ea89af136a031447e860f08220fcc1be8b16811338e432e865f072238cc044885d0e360f4443c895912ba1574514823510862f042fe8b0e87a316cc02c85091c4e19245cf865f0ca6385c5a283d107aa10041eb898f0ef6210c422823517823772044c08906fa2c5a044ce391c6614242d9805907fa197c70c8b9f0ef60f541e88b0f1c4e373437787eb01121afc271442595e23472208c059084a10446b6498f86560c54518898f046a183a35fcb170c4e1afa6e6c0c51b9938ce284805906be16cc5898a5f137e38cc1be8b169c3301641918e189c6738cc5894e458c3a05ec2aa854a9c87339471ec86b1095146609c85189b9b2c5c3248b9f0ca60f441ea8dcd02021874280817b0aaa229271dc17b0436082271cce390a362c5a71cc39108ba189c58b4e3387e20ff445d892f11d130d661a8f3c9b9b0f542018dcc9c6302240834e2f8c861bfa0acc15102b20fda64dc089193538b658b862716612f565898bd512ba0d0435d85429c5708cc31685949c5308fc12088769c3b2c3c3148185052d2f8e587862917c52b3642a8acd108937766ee8b0e95e31da45788d269c271d1c50543918722146c58b43918cce1dec1c84871816a21c26f9c9bf19931aec6db46678cbe0304709439199921c6c390871f07222c4c33387d500b20e6c1af85b30a123874195884b1562246c1838b170fca0d946f9837d185610141fe466780b22c3c1918e1887230e442d980bd10ee118658b86270ccd0e4623089bf00b2256c1af85b30a122c5c1c8837d175a22ec1fe88fd07ae295c4744e2782a205641fe40978266025a664c46102923324589895b103a387602c85b3162e189c70e4e259b7a0224099809900e602ea711c15102b20fca710c15102b2)) (q (ReplayFast.packedGroup 6 0x2c540448b0c80c70a4c09f82c7060e04fc2fa85f700c603a413c8085078909e609f80e71616197c588865d05fe09e43ba8b0d01120aba13ccb0b0cbe039c588865d04f2023c1358b131b862c540448b0c858f2c2c32f8a3101ce17942fb8b110cba21143608a29058e2c3418880ad01120abc17f422781ce17d42f286490ca62e7c1bf8227069a0fbc58b80bf0942126c0ea89810b462f9429f80b30a010dbe32f8b1101ce197446581b3161625ec4bf876f0b4e22144788ec3029a2484586435381ce19744658b0b0bea17941a98227069a0fbc05f826b08aa2c4c26f89bf175a23c4473435381ce232c0d685f50bb222244428b1306be13b41358ea908e50d3607388cb0366089c4518ec285932ba429c406596223acc7398b1480c72c2c32f829314620cac07385f50bb217942fb8b110cba19243298b9f015a029c04582c7108a2154039806505020a5c15c80631c4a124458b8b0d170a2c5427c855112ee0f32163ca29161a022458a83cd12f625e44238aa90fea28ea157c921162a370c58942939616197c588871b0e3e225451482798e7e0c8409f8b0b0cbe02f417f8279060e212c586860f00a62c5c2d6841084f3023c13585cd162509ae27680370fd5054e39f818719ea2c340ab88a4827f2c2c2fa85d90bee197c5888b9f002a000400b813f04d6054c13c8017002200040738b0b0bea17642fb865f162219743248653173e1f2c3ef87dd0faa176c5148895161e2d7c4218d1f16260c1c047835301ba0a0420d84ed1c9e0f940aa803d193909e6518871b018a1c7c44a8a290b9a212c589830710aa023c28a878901ba2c5c1b7850082a72c2c09f826b002e004400a8b9f04f20cac09f800101ce17d42f285f70cbe2c4432e8b9f1562054c390871f106a20dc5698aa9030e1fc414b80a3161d09e63eb8b1482a72c441958b0b04d6000468f83cd06a613bc4df89b9138225ec61689770b2609e450283e702a62c341638aa905260a1c5928ce510d6211451486ab0db509ae558816c827f00040738b0b0bea17642f2865f162219745cf82c9151a0d341af8359027a2c4c52f8aad1556283c23a849d06560d7c1ac8b131616297c507813f027a0d5c5888e9704d620dc19e885b161a14342d98b0d00b232bc1c583fd0be633cc02e426b95562ab4585813d00022c446cf808f0aca0d645898a5f06be0c1c428882f10b61434157852919ca31f44dd826b1d3222d22b2c8451996225224ecb15011e1744229849d117620dc42d83c1161a143424680a3161e21ac3678a170da112761c487210e3e33d45694475962228c438f8895145233d439f434d973e005400b834d00221f5a1c4cb11162622ec3aa884510b61b5c42882af0fd6173c02288ae869b2c5458680e70bea176432e834d05922a340008b0b0bea176432f8b11018a1c7c44a8a290ade0e2439f80e70bca2e7c5c584750a1a276c00d8d7a8713023c234434d879a13bc0478468859300040738b0b0bea17642f285f70cbe2c4432e8b9f02da2c341a6830710aa023c5db80dd08d211ac0fa84ef05922c541e684bd112a11d439f434d961a2c2c0b6800101ce17d42ec85e50bee197c588865d173e07d4554834d0e3e2254514873f1096061c3f88838869b000458886c1108a21243bc8a29069a11a43cf838888eb2e2c286849b0a0233d423d8c4687130b2458a434d8122211c13380a50fea2ec2164c017002200543eb42c7879a36c4277834c83eb023c23484ef09da2804589416d86be0d6472b8a0a81cf256c2fa85d9161a023c0738b1309da24945fb835912423aa2073c65f16222c2c54e896f12e228a44ad8b0d011e259c2fa85d90bca17dc0738b150b6601642848ea11cf602b443b8e2107e20ddc0748bd50c1e0bfc438804b0656337418140e796162c3452f88bb0cbe2c4454e896f12e228a44ad808f15162a5454c85f50bb217dc324865301ce2c2c52f865f16222a744b7897114522a2c54c895b0bea17642f28b9f077221543a88ad3109626446408a0d04ba061c195838881cf11d4183856501ba1d0c1a48a0d14160d7c2348abb0ade01bc27784ed0a02127410b8539015a000c073816b06560c8c18a816d161e07d41648af9103e0b1a23acb0b14be197c5888a9d12de25c45148a8b1532256c2fa85d90bca2e7c425884513220cac608874713de2834505825d030e0e261af8a610ade0c9467a847b08ea22941c48c2a884703a421140e7961a013452f820903ae061c0738ad300e21ac4497882c88470bfc02981d680bb0174361441b854e106a20fc0b70ea5106e154841f0836108c18149ed89de14e44928471011a27b2710ce210ade058c0aa8b3e881310241554cf799ee1d4a761c5f50bca197c5888eb51d520fbc44a4ec1830a0c8c1514ebf8b46153c2a44eb78ea2320275ace9f0bea17642f285f70cba3a8475482ff092202b4286808b13620384277846c9d67256c43c4ead8e9231e274fc099013e3a7a755c09f07093aa62fb8ea1093e3a7a752c37f11461232735cb1706ea39aa750c09f07093a7e05682fe9d3b27644d84ccf962a14246674e99808a1faa657c9670a1232bc42d4db1953a1f7c3ee87d50312047c587850d014636c22e8c6070f26174274bca17162e16ac2a44e958da22c326bdc5f50bca2e7c58b8d7b06f615b429f854901722fea68fc8d90742) (ReplayFast.packedGroup 6 0x2c5402c83cb0e26089a0b4c0e905fe014c43841239d7630f2072c5f7005a0d245868b170fb631ec70d8b0c808f0c1c047827c805b023c0318b0b0bb217dc32f8b1107a200b2020c0e701f622e201cc089137e0392016c21916262c2c58680e70bea17642f285f70cbe2c4432e80470eea00b40998e7700f201a43c98a3b0faa00e4062871f1992311a016c65f16222c2c02387750ef20cf410c8b1314be2c3403180e70bea17642f285f70cba192432980ad03d602b432f8b111616011c3ba8779067a08645898a5f161a039c2fa85d90bca17dc32e86490ca62e7c0168ab31d5605b402081490e3e2c22020cab3161a0104062889503ae222c1158135142a0dfc0cb4041962e06240988694805b197432f8b110bb217d407382191626011c585833d161a018c2fb86490ca607c4016871f0292062402c804d162a0f343c98539042e0a24020402d8bb2018c2fb81f1015a197c5888b0b008e1dd419e82191626297c586802d01ce17d42f2865d0c92194c5cf8a290d760004445822b01d203ec14880f90246046425a8db71be60e142368105194a0bfc0ce8169008a00cc59187a306061694112841e8523054c09741eb84fe2acc755829302da313458b85ad164207ac0a48695016a085c1818793077500e642d83cd007107ae38f8b08832f30ac368416d8eea1de402c8053162a0bfc000816d112a370c3cf84688313216c286818911b22f441e54189961a26bc3c98289042e14da07cc0fb06fe000407385f50bca17dc32f8b110c92194c5cf80f91d4a0fbc1a688f70da204440f581e503aa00cc0cb807081f30dfc58a85b307e221dc1c28dd9052203e20a9cb0d0a1a12d46db885b0f2632940ce81691646169429b80b513d60c0a097c22b06fe00040748b0d025204bc0118b1716aa1b42097c129026a2c3443882bd0b4a2ffa07dc00100b2014c1a68b14808f08645898b0b14be197c58887a50d62011c54687df0fba2c22023c02d04322c4c5858a5f0f4a0114073865f1622212c4c8832b008e04cc0828e7700d204ac09782c6808f197c425865d1622211438f899104322c4c5858a5f0f4a1ac4586802d00c6039c2fa85d90bca17dc3248653173e02b407d832b1616297c3d286b1008a22dc0a98b0d04560dfc02380ef0da1054e195871f161a2254569818702a633d458b88a50a6603bc181804d04d103ee13f8ab303120a4c3f88b051611011e115837f1182000458b86d116aa243408280fb09de139c25a86830a9a26d458a89db008d09a61118200843317dc755808f043239dc056826885272c3c0518bb08433086454184ed0bb22c2c2fa829300f211cc1af89cc852717dc75580ad04d105761ac835d01d20c0c280815c84d32c5c63d82ff12422c3210cc02d09da176403180e70bea17dc32f8b1103121b4c047821903e22c541348aa9156211a41ac8293161909a604785f50bb2197c588865d0c92194c3ef87dd0faa3454587824b054e106c15480ad0a2a047c487826908b614e40ea858907d109a62fa824b09da039c2ec847908e636dc1ac8e9305fd08662fb85d90cbe2c4407381890da613b42fa85e5011e086438482a91b7a32d43508b0e843302b4047839b0bb22c2c2fa865f1622086404784ed0bb2039c2fa865f16221f545548ab108d20d641498b0c84332c3c153811f15e22c320c4c7cb04d1047e276846906b20d4a016c49d0cbe2c4438d8b0b10ba12842ec80e70cbe2c4432e871b161621fc1e287df10462c4c3ea8b0f10ba17d42f285f70c92194c195883307ce0a7415282a7083600b458887d506561c6c585887f10ba20cc61d87df10462c4c1d48189162a142410c8b0c805b11d458a8df9023e34544f6850d1aba00b42c4848f07c20d7c1ac83a71d8512863bd8842893b197432f8b1116163acc58a8089161911d64f28b1687cf1f540518b0e84332c5435184e304310f1632f8b0b16221dec6cf436f938e2c4a1a9c24b08da11a417f815b060600cc63442c78a1a2e2c58a427998760c1c0394039904a2c52016c039005a049a09fcb110e3621fc6cf87df1045018e031813f161a0a4c13c42af8166033410442938bea176404789211d52249213ccb0d027e17dc5898279003202b41498b0b161a006405685f702920314750860f05fe160402442939d4204d42114279827e018c58680e7161617d42ec85e50bee19743248653173e09e40a48315167a03140478ea10c1e0a4c586853903aa169460a429388d611b414980c51176174425a81511a860c0c05980df11490a4e58a85090b66350c60a829284f32c3407385f50bb2192432982791176023c1578db70f26085c29c8ea90166014c10442af8bee039c7508b0d0bea17641578b0d0bee1974750860f0bea17642f286490ca6026474f80ad00a6108c09b82c70ada169472e81d501e611b2163c0bf161a014c60a88710a7211ac0a885d0855f218402982ff1d5202b423684bd180d0a4e711830284f32c3458a85090b6601643e082270132027c30788770795089e58a805910c1018e09f8b0b0cbe2c440318227162a022458642278cbe2c443ee87df151a197468a82790cba197c5888eb301ce023c1a9836f05f6089c446888484f3176c44a830b00cb338c75a4063827e039c585865f0cba019403182791196023c1a9836f05f62ac4113888d110909e632f8b0b1622))) (q (q (ReplayFast.packedGroup 6 0xcac30b8cb5066e127429c417f92ce2c340dc817f14622c5c19586350a3e16b45f882a510421b6472442a381462c34058817f0982131426782a30c6a2c5a151c323093a0a8a250c17f0642256c0518323093a2ac425082a30c6e18b44508d1b162d0a8e6d782a28a67242c11544a19126256c48b88688163133c48f80a1105100ae0a7802b016112760518c94892327c4638448f96f22c6223ccb151b0e0df41fd447595b6290a22dce531631115e10382a519f9111e1af84570d22282a20fc08f08d211b406e815b1935106e1af85e287d33d0c7bd87fe87cf023c23483d193e205b20fecb0b14ae1ae40fe403b807603f20cac1951a190f1675884ad15250eee3e58ab31159058e1ae8c0102c6320a1d4c0730dd90e9e1ac846882332c2c3a28b82822f01143d240e78266045c08c811301cd0e260998906870b0d7c0a64353994e32a42a2434d8eba1d021a5c30304460d2a163c6190966304a157c2f1192d06761ac809480f3067458b406b80f201ac15142a5840e00d41c5429d90862ef433e4293811a0a4624f846c844f089c58c428b810a0f8a144cb150b7201647448cd084ff27c469c42798ea22acc12e425596221f2c1dc8acc84972c644b3822798ea2f7c5d2421992362c62107c5d312722c5a106cab11bb907d663782fe83e3021412541ed89da00f467c41eb8ea22acc508419d86e633020cbc77b15bd0626215835908dd05b630b8615115905a628684ff1361054e195831d06462c445d187c2827f337c29f412f8ef62c2a095c2af04f6038c05b8208823f0bc430a823b191d03ee11d861501b903e6107820d0695039e05a853711ea0c0a072c993132e2c92056c13909f204aa052c587040e00d4362406586be11aa016c02d1619018e58786d906061b4c059829a808f14344ed849080831a6c3b9803997762bd2016c65f162200b458980e500721c8438f891a8073023c02080ad005a2c4c490803906220bfc63d8b16807300b458980e50072246c02080ad005a2c4c27680e515362c2c2ec85f70cbe2c443bc83b9108a0c1c06e87eb02ba00f46854041805a2c4c0728a9b161617d42ec85e50bee197c588808b0082018c020808b005a2c4c4908b0b0cbe2c440448b15093e011a031c92512361de41dc8278808f13b407285f50bb2197c588865d08e60d6448d88d100c901060458133005a2c4c27689211616197c0728a9b0292039c2fa85d90bca17dc588865d0c92194c5cf8311008e022458a83cd12f6211c052849f08e602ec1ac860f05fe2c5c2d681811c3a2294386819b040e124427c8040808f17d42ec849f1249010615c8a548073197c58580e515362c4442e8c8a805b00b42fb8ea0805b039c58585f50bca197c588865d005a02b402087210e3e00e42fb87db162d010642d81490a1a39ec4ed8b1500b2026443040398692246c031402d81ce2c2c32f8b110cba011c0448039162a03e4585865f162200b402087471ad2183a07cc71f0e42246a023cb9f0cba197c32986490bca17642fa80e702a6011c0168a8715362c44585808f13f227dc44a8b17029216b407c857f0c1e0cf407d8b11108a217c5188b1714be023c45d856708d22ff4447835f0712287450440fb962a0de466740f98b5a216c07d89db033a14dc3a9804d01f103ee2d68b1510ee333c710837902d103e60bd8cfa808f023c58580f90292197c58885f70bb20d243a88047176a1d1c07d80e70bea179432e8dd1025e00040b6857f16d60cf409f86ef108a30ec58786a30fbe176c0fa811f0d76289c358835f027a22bc47d8cce82db03ec07c812f0bb20d2458587510bee07c413f814902a6039c2fa85e50cba2e7c0f583cd0f26223c0f28b0b161a052407385f50bb21924329865d003201340c4412f8bb20d2458587510bee07c413f81490e8e054c07385f50cba1924329865f0c1e065c0f682ff00a6183c0a4875106922c5c34a819d162a04bc1cd816c83db01040f5cb1510ee05b20cec3cd042e1e4a097c2ff00a62c5443b85b3156a0d2458883d102d207b4588832b0292212c4cd89a3112a095422340fb81ce197442d80f98cbe2c4432e871f0e420d240a980e7161617d42ec85e50bee19243298b9f0e8e1d4448d80f9112a023c000822b0c1e03ec09741539616054c0ce89fd02a506763a3802c82a7197c588865d01ce143442d889513ee197432f8b1101ce143442d88950002183c0208509162901062ec802d0692023c2fb8b0b0ea207c413f874701ca2c4c07385f50bca197c588865d0c92194c5cf88bb065e07ac28684b510b62eb42368469018a225438480010456010417f837f02a61b4408c819d03c907ae0728b130cba22ec2ec802d0692023c2fb8b0b0ea207c413f874701ce17d42f2865f1622192432981eb009a014c17f8001112a0f341e08793194a39ec144821719ed07ae073865d0cbe2c440728b1301f22c2c047802d0e8e1d441a485f70bb217d42f286490ca62e7c097419d8066040207cc5d9005a0d2404785f716161d440f8827f0e8e0394589865f1622052444a888b01f208aa097c1f104fe21843898189025e22520cbc0e70bea17642f285f70cbe2c4432e86490ca61f7c3ea86bb161e28ec191819706461aec2d980590716054c1458860832f2c540cb804d00a606746d8419782a6065a0cecd6905fd065e1918d6482db) (ReplayFast.packedGroup 6 0x2c44331822095e72c541bb83ad07e12bc600e8e8c8d3b08f46dc460594a2222c34e45958c0a2e7c2ca46a9938e1aa2570c019004232721cfc539073e0c0a38ec62d085a1c722f4c5e909192b7e1cd85cc82af2c3458b87e3178a055c4f540e581ca3aba4f2c967086227924b6c42d05fe0934145495792ae25b44018e5895bb189c5c94acd80b216cc1f8464586be0d74322492b86ae2ad23b3c7ef0ecd204e0c2890e8d3f0df445a42b3925624a4159869f102514be58989c711762c4c5798ae10a5d2aee38d89db18051ad628082bd06ea1b42297c52f0d6a2be255ac023003a29da550cd3b1a9d2a760ea856e89f7197427d40b1816228ba46fc08511bd17a631b84310bd23492238cb17060614e41ba847102be1b42362c2a50d8a081a293c527147d0e56011801d07292a6e1ba8b1695330af46234a93861a0c6c59142e9846a1f541744a8d89da298a189c313179d2a2e58986b915f9118658b85b908c12a1e46788c518f22c54589832108720bfa542cd8d1b45182658c8627085a182253cc6ff1acd26ce4bb89b312d231e2538cb19085a3a0a535cb151c961ff46e949939632091c4c94a6594ce174a531cab11a812956435884c947310c42168d2490ff1ed443f4587885a1854492402798e6009c2c34a1591b2233c40c44af895e1b62504c7d51159281630b808f08d119c627183fc89d713ac338462594a6189231fc617196218fc5b943958a720d741ca45078a0e2c8a500ca511aad27e63138b808cf319e458c49ed9bee2c624eac37713a927ae5878185054a2f8c70e806910710a5e58781851c3a0a5c31b88aa9347061402d897b0b0e28f2487c9a31619132e42e84ca91cb243c58541dd83ba2392265c77b099526e65868059161a06044d1c5b90715266e21983a6932f06145864993963218a42b2445188a237824c0cb1509c616e470a87b2919b0ffc466497f811e18541d3497b80b62b6c1c5497793622f644d748cb938e232a049c093163103960728eb092c30ffc2028c9c92b3115c150494f8a7224924a3c7030611245e3ba87790b420cba08ccb0b0eea0462487c6b90f49242e3bd8b0a8b4b235c1ad42bd96aa153c2aa8bfe856f0af448582bd056e1692485c5a505720c0a47bccf119f51a9e588877b0d4d0a46045829091eb231469448f195ba2c5a473c8d910310bde17b82ec84ab25bc4b88b1114520952468c5391a5523361ae83e4814b2c3458b81850b5a39a404d860f014917d658681c100a617d2465c6bb1361231e06180c51359230658b830306ea152455889f1185636722d5cb170b56146c3f248b5885a14e424b46798c4e19e2451cb13156627c43a88dde911b1ac436e488983521aec3b7488581d63462076c0f301da2fda33ac0cb006e19d21c8c7bf072121fe5768a8515e921a611d8b42817302e4100486392de25c42d0848918fd212646a88d71b21211e19e877b161a34242cb483f8602228c64646a58dfe2772049c9f101250f163528003078920e622b817b06052056585875114a620542448e38906f03746884835811e03ea419c627085a2c82417c42d113d20a658c896115ed024e559843a8103020404988de904b01340eb48239632093439f45b194be3ada2d2c5a50b622c8a164c2c908d9207e58c895b15ed02b60568b2290332c54284837d19a120563a88a5304b9201617881028f672d84181441d8546107237dc7b30df51ffe06181008feb10a4149429985320a5a3ebcb1105e22b642cb47c3987a1e8e3448eb88f3f10a458d478f86560c7414e476f8ef2289a3aec09b1bcd1d16062883f0b2d1d0e588878f16da2faa3a0c8cd1bd91cfe58c8df10c091c4e1be8509092d1c265858a290f491b6e58c851b0cba2a8a36bcb0d0b5a2d62361c5a116311b0602482fe8d5708b41788b5c8d43007c00c84310a72084a348c84510922c34195805907160cf458546838d322b8458746778a362c5a2cdcb130736344a2c6c34f06a234720e4cb0b067a072222ccb0b14c6166a1e7c045079d111e1cd858c869b116422342af9cce2c52133c0cf055d0996133826482c7058c589410d835e0d32073c10d01cd19d60088e7c8c07183c69f45ff92b62aea108c211161517e65ee8e2e8bef259c60442b3856620522fac9591619021e12080868bcb218c58645d99b3e2c422e8ce2b1631173670b8b148b4729c458c45898bf22c622b6c603163115ae56d8a6a8acb2c6433b85fe88772c644568bdb113d0a7614e8b1083e310ec0f84533811639da267cb0f0cea2012262c4451d01130653288c6894330a458842318462251a24ec1ad111111f64b7894e878b0f14757439f811a249219bc01d00322bd2151c023003e2bd20a7c35d0936320a0a2c97114f102c626784c1016213140a28635162d051658b8b0d014605fc76086d900460dd419b40b18982133c0588d8b161902c626684c50dea053c40c86f5073e2c4c0588b0d028a053c1518b3a866f05fc05185391cdd0a8e56d8b170c6a15aa121c04501fd02c658684cd099e0ed41db8243099a131451983b7076a1bd405842439622090c550417f86461272058c0b107462c4c1518b0d075e2c5446c84cf098a133425c84c109422c2c1908b0d162a14cc44a817f12ce2c343e5808f162e14843ed8cd708fa09dc236417f9456023c0bf8a3900b637520bfca3102fe)) (q (ReplayFast.packedGroup 6 0x251a0f5cb0b14a61dec42b8ab313e207ac13c84ab0e06298265dccbb162d01c611180708b8b1be42e2886099bf297c5f848ef91de23ec4d8487b9632189c28d887a99bb2c641dd88a112e2246a668cb1506fa14241444731938e1c6c195805b0e6204ec06081d68bfb08cc2fe4be5818236aa393c4ef09ba26d2351c6370d461c9a20ec76d0ee638dc5898d59083a12925abcdc116ae2f9234cc6991a010f261e48c3c999f188c30e8b22999307045864cc1826638c25f9c08f17e51c1628689db01461c1265cc781147d2efe4088d6b04792e7671f8bbe97232c646df85a2806b03ac01a83028f470c7467546b58d6a2c5a17bc64d05ed1df6720877c87930f243d14ae3962e236c5ce854493cf0604499c42f19fd23364668b12910b03bc6e648838b7232222cbcb1101822b8a11cc9e7163101fe069823900fd070e588859716da220a096c1c3161900d6442803502591ca679e8a1d1e7d1b7e36f89331626101c58a410b82161ca45c84cb1961a1f5411a8939162d32be1be86350a12340a654c87f10752e366e08be5100639521fbc3f7171a0fca653c2f11616065c5884b5b873a0bfa0e3c1c7009500fe01f8d3c87f72c5420084f707f5241658681bd16b600d465d4825826a2092474c905120223a25decb6f113e08d449c4b9b961e028c49c8b7117350e6646c839917790b4611a832b05a114660b385188ed31da46938d330ecd326e6538ca911b5325e18585a0992b1dcc57a883a991f303c6808b5f191b1a646014c89961a016418e80b49903347408d4c7d9a3a1db263ac30304361eb2597c51d06f22cba637cb1510ee2062635c32b181131a658682170ea522364468b12989b2c3418e8b52988f08545924c298c4e0df46ec4bad98522c4253fc42d0c4e36fc5d646879632189c343454d89ca30ea209ca7f1615102620484130db1103e6dc8af88813102420745198a9a059428c49939632197c4c94c3b8c5208cc5d64c39868221e2614ca2916b12b7628689db15b90f0e02c83c2983f224c4df88e8981330245864c13842e3026103853702f6013429c4c0793b625a44d64c039afe20ea5f8cb130d72271c41644d792b6135a08dc11b1a4e34cc6f5469d8cde1a725f2ce711a912bee7388d4a901b39c4406495795f6255a5eccafb1cb519fe33f8956977f19fc72d44639b42118a5afcda11b2516362c68d7680171634005434f869e35da4a2c34f1af11dae1a7800a8e171c2c3b5476d8e161db23f7c70b1ae91da63f7876888a31fbc4a2411b82361da2227c44f08a1268e4d18b0c888f111c589415782ae2c3a4f5c9eb1619029605080a48f671ecc58a483990722c324c7c1c3131d0ac615d82b105f22c4c2e788bb02992cc65af8a0c87230e44588483f9a2a20fa123c247161d05860dc816094470ebc5114ae196622c4255ec01f15c102c621480b0841b083458c43bb87762c62502cab11409296e6e48b128c4b27c43124829957a296a3a2c1b1105119d611a8744873b0e7433a488983562222086c1b302190a2e217828a8d43259c35041e78c6e079a248c491163110de5ec8b1081ab035421b4ae5977e2c62302c605162516562ca8b18872b0dc41ca44fb8dc213ea251c65d197110966d5858d0fde10945f2838d1b722fc46998cb3163e128a4a5cdab0b1a2c3c6bf894b0fde0e342128ae48d3b252434e838c874b295c1d24ae595ca36e21d2c8c5147d036601b81bb074a03625ffc11b12892ff6276835d17ed2fc66bc8d7505852fae4f887a090232c3c6bf881115092f960058d7912912b966bc8d8d15c9275621589d497bb16346b5800b1aee25224a5cd7f161e002c4a58949102235ac6bb4bdb8c6a2c5a02fc05f00520bfa5c7cb8f16252f6642a8d54886f10dc37447ad8f5a2c2a5eac4f30205021e009808697a302041814acd959a2c52461c8c3032d2f3e46c858f177b065c58940b9910a02e256ac5170a5226d205cc111021e02e428048e181de1b4a18ac31508451ace58988af105a0d7c60f43c98fce1aca058c4dd01610ef602c83c886330cac18b8a30812f030418c809682eb2c341118174848f2c3418b8247037a0ef20bacb0d06462b520b0c16102ea14b447044818042007c280848094ef10b453b4bb7808a1e925dac0e90a02022c6304b7796ee2c623d1ce870fce1e8a5d8cb1101822bfa475c7bf109e29520eec1dd11d5287e79e8f3f143e225c43f8b0a900f380c4038dc48ebb0aa424f875c975b18542da478592a2357a2dac595005a146c30545539b8a353440187848a1f143c2da8552974b2c3458b88cf11b220625d1c77317270cdc3da8d9a97172bdc6df4b8389da0e9a5c0cb1706f233025bccb110ef62d625b0ccbb161d2d7e3a3836511160c025aec08f09da0bc45e34b058a36197c5824b5996221c6c61c4b5598d638b2582c23b13f109565888255160a3042598c663191128de58b8c7316611bae04786ea9447198c602481b961606b40d48a5f0d621c221decb0d161e2c5c2d68156839f0314060867c839b27f44fd8a371ac106d60e781b5039a0a1c13883bd14450ab640d82ad161d27e621689f896a72c3402c8b5296872b6c2d68a3c967b18845914afd8a3628fa57cce4d162a255c4c18d5b0cfd2bde276897e8817102c204438f962a13f41c7486990d22c42481cad91205099e18e82668443) (ReplayFast.packedGroup 6 0x66409880ac822f2c3c293808b1616045c58982df0ca2196c16d82cf0232248458b8c7b011e13b4145810305fe0af40c08b848233149c045865f16322acc3e5871b023206ac0d781b30b890466293808b0e3606f416f865f16322c5c16a82570ea2215455987cb077639d435e8ce90232051437c81e68233292c1808d1503b502060bd818113ce0c0c04082fe822f149c045865f0cc62c2c52f875110aa2c5c2d68b1915661f2c16f86510cb60b6c16a82cf037a0e1c45d81191036337414586370c1205a435a8841022e24322e2c66914961fc466e44ab91e6241a0b4c825162e14e435a8e7903ae108c02983210dfa0c0c0b48d430d5214344654387962a2c5c2d683870f46060415e85c282332c2c38d8a5f02310eee4b88d1509550e1e58a825518dd095e58a8819137223f41e1411982320e1c1dd86bb162a142412b44ab8e361f2c4b8896f0b42292c0edc1db0ef21e1a1ddc71b11760e1e42a87cb138e1abc52481db111105a66a181690711095604f83c28117149c04587cb070e2c5c58584ab13fe146c290825507761fe447344ab870e149c7348b17030a18d42d68e29095606e40e0860f01d224cc37444ab9042113410e85010eba0c0a21bc61916450e1e5858b17161e022c3e5852707722acc1c3892118f610dc53f8526886f171466e438781162c3c5858b13070e2acc3e583b90b8a33721c3c08b0f962c2c42a838715661d442558a5f0772149c58b85ad0a3610dc062871f104a246c5848b310b6219a41af81870b8618545a08a768dfb2c844f388208b8b21543e585cb13e212443f88254896f38d45898b151c961ff46f444ab86560524425871f17350e1e585852701122c54587808b070e256c2558ab70f961dec52989f119d6233c58184b7109e299452344ab8116149c4ad87cb0946248a1c3cb0b1146022a1c0c5391cf1097e04f848c84af052435485c511760e1a045cb19085a149c0458c3b162d022e58c842d0a4e2c5c0458b190c4e146c22e408b963210b4585852716322c3c58b808b12421efc28d86270b5a215405e825f04ae000447881870ef62f4464542579b7e1f6c17f408b9b56149c58c8b0b161e32cc5ff8c81128a20446dc894b0cba3b143248653162e146c42a8f7d1d362c4c71a867f1e2a12ac743868910661a044c3898d01162c642938b0f16162c5c32486530c4e16b443e82170ef6160c635839081172c5472587fd15a237047538ebd18ca1854343808b04ae14cc37e8e3f14d60e0461e877b0b060b641c88f2906562a9c6718dca8dfb34cc60b8deb1a3912ae5898b0b14be1d4458785270f7e0ee442a8089137e2afc4498b151416178c45d86b7163a12ac37e86fe9a3f31f43b94d199c6e2bba689ca291095319e6508c6698fb2c7c6598c7c995332a43b94d11938e0e161af8a6e81172c4c45d842d1a8a0cdc151887f15ea085c53b892701161e4c1c24d0f9c7e29aa686c50b1ca1342620b83f29737297c3ba87791611239e7198b9a8c13007c0bd86c482d313bc0b4452791ce2c643048d09162e189c1be85b901822c2c3bd87a30a12285409a8a531ace149c4ff817b0fca10b45fd4d098c12342470c8b0e9a132c2c3df8b170ef6215464583b90e3e285453c4c2995da1ed461446d593e61b52681ca51183d33fe61a8729164918263048b1711ce2c645858b1504661e844ff868690a7028c27f88528c1333fc58588e716322c5c58a87a113fe18543044cff961e2c5458587bf19fb215464583b91bea1e8267dc88f1b7d31067258b150f56310244bc8970729084e04d849f042533de46c8b4499d7233c6eb48e796162c5c5f588e704fd20be218882e99c7013401781d6900f390472a8806928338244a0484f909e38f236fc42909fe33ea156cd97055a36520e9c0230042042a0e8c1d103a61b7a65dc0190036042a5d5c32b175531066e08e0903d5024e58c87cb01252eae18e8baa983f307c5894c2998822bd260bcdb3182e08ec6d54b8b847e13945c54c0f9d0e1a2468742d9846a031416c8c8a980f23143bd8c8b0e3e1fa25e8c74911292f06313842d08b921c60eb80e710e120a64e2882890b72c5458b8c2908c231ba42cc6cf10b512de42c8a4f096d2e3663d82fe971322ec3bd87e915171c7c6034a4d93fe27c42b24a498b4226ba3ddc3410f751abe4e386a90d5e2922405cc8917a11ee62a98e8e8e6b202c39a4719837a2c2c63c8d3884370ccc10d87b88e2b1c6438a86fe928f22f469447358e6a0c2246ecdc515f5215e06280c110891fa652886ff147d1cc63bd8bc080bf149402f45f7956617da381c6230a0a394237bcb0b14a61d443d08ced13e60eba2b5c2730ad519e63d58b5683d738fc0f5404980920c0a213cdb3181d0ebe5858a29171109e658587510b21093e1d7839884232c5458b881908c209120f5cbd91719076e0ed8a15162d076e58581db163207ac13f41fd94ce293452041eb8e36076c02d842716161dec58c885718a612446be85a115b6104437b41e783ce1fa20edcb0b0e36215c64581db0cbe2c2c13f8d3913fe2c5c30a860883b7215c585871b191607f4216821116161d4438d842710ae322c3bd832b00b632ec5878bf903b601140f58b17085a19e463d8bd3049e0b64126851511b908465858a251a7107f6585877b10ae2c4c4e381fd0d72295c54587310422))))) (q (q (q (ReplayFast.packedGroup 6 0xc404580910cba024a048c091161e022c1258031086a1374517409180620ed41db8b0f01162c5c3df85f71721021e4358d12810338fc5358e8e80ff21541dc8c0680d7188c194850e80632c2c42a875100621dec5fc808b0126231440d8a5f00fe01ac6ff87e904fe34e40488b1715b61f2438f89ff0c522e5c040856480d72c2c01888550ea2206c3bd87ad00fe021c045806b0125021e3bd808b0126231442a8b151516027458b86a50f8e1d2428d8a69022607cc3f98215010e1d7a089c84b048e17dc4c940878c7a21ba03fcb0b10aa1d44018877b17f2206c0458b0f0122044c58b85b916162c3c02c808b10aa1dec3df88570ea200c43d688c51036297c414807f02262c5c2dc8b0b161e016404588550ef61efc42b803114be1d440ef87ad118a206c414832b10d621b471d8087161e1efc04580930bee2c5c28d85831781021e2f7874b08221edc3668749010e1e740a2407f9096263c626831d191201fc0c389d713761d243ce89b4812321543bd87bf10ae23143f48c0712d21c7c386856701220bc426f4145964a14a44dd89b482272c2c587808b10aa1dec3df885700621d44049881b162a2e240898b0b0ef62c3c3df808b006221543a8881b162a2314545809d0e92061c146832101262e2458b851b0b5a1a946a889db14be077c3d6832b028a2c3c58587bf011600c442a875110362c540498b89162e146c2fb8583178105161c58207054a25ec0298225043e162c272832518ea2084311861d1656023c1a941139096263c32f831d185d02763ce8a81060101fe5878b0b0bde0e2c03f87b70f62061c36684cf0ff62b2c4044087961e2b14400406b962e17d4035407f96161adc53d406b9d1607c4035403180621dec585406b962e27245c082fe806301ac4678b1500623864587406b962e00c4035807e81032c3c18c8c8b05ba055a03fcb0f0646022c0498629030a28f456d8b0b10aa294c69c841313fe27cc4fa81750fc6208444a8b97053637946914031962e2c2c04380590ef621545fc87bf011616e403f80310e361c5c6fe872d08223ab44bb403180d62c2c529877b0826021c02c85b900fe04c418e8537044626e44878b130ea221545db808b0f7e215c018809309da10e404e808b00d6024c5898087087213b4585875110aa294c3bd8bb70f7e215c03f80310b7201642098bf90bee233c39b8cfd151627fc37f831d049a14dc4dc82f7085a089410f84e9059e02045bb8139199d027612689e716b6202c04288df07fe0dcc402811307e501fe04385b900d62c2c02c885514a61d443bd81df08262c4c5db8bf90f7e022c049809d0e361c5c5ac8dfd18a61cb43c788eb0dee06ec43686ff12ee290c38c88d904e615ac3a48a6d030e0cc410084ed085a2a1c466821b00fe0d2a04ecb0b01161efc42a877b10ae024c589809d02632c2c42a8a530ea21dec0ef841317f21efc67e83b9108a212c1e7871f10da1b1c37f85c10ad6290a04ec2cd037606dc274408780d62c2c3df885501161dec5298751176e17dc0498b1513b6233c39b8cfd19da2a2c37f89f3075e1c844d9842d09de021c167808f0fd5021e58b89ff0c4e1172040c08f0d5901c6166808f0fd501ae0458093162e01ac04e8081161e1efc58588551216215c03881810f2a212c18e8b5280e32c4c4858b0b14a610e4587892105fe052c18e8070810302045898c7b162d0206098806b161e2c2c58980810ef62c54045895110f21efc58586490ca6215458b851b124226446df808703021f6c13782750f120af45c24087817a0bfa040c13100d62c3c585808b01021dec1908b1309da1efc585865f07722c5442a84a10e3e328c2c085690dfe01140a283de81032c2c3bd8b1312420bfc272808501d204c432f806b161e2c2c2768855013a2c5c2d6839116b2128419588a7194616042b4804502c62e2c04381010102043c1c5414b8f7e2c2c42a884b065601c20a2c35f107d04c658b806b161e022c28d87bf0bee2f02038cb13161613b402c839b0ea221545db8413119a38ec6ed8501080a01c204ec09d162631ec58b409d962602744908dbe813b2c5c5898c7b0c1e06e40748b131242020c5d7406b962e16b428d8629030a20843f1806b01162c5c28d85ad178a1f8c585885516260cf40dc81450f7e04c432986490afe26440a5809d090a2a620a5c60f029604f44e94145962e16b428d8bc5046618a40c285130536183c0a5826d0b6901ae0a2823306462c5c314818500d62b5a0a2c21d089a0c0a098cb170a36248473484f50bda09dc11889e882332c3c40989eb00ae092208bcaed083902b62768cf8811702b42938b170116045c29380ad162e146c58c87cb0a4225bc5858971145227fc5598cf108622c8428f808b0a3a035c18e88250ea221542d681bd0b62297c5068891103629845698325030e31d43a94117962624843ab8c72815b045c2938b170b5a02b455987cb16161d4442a808b037a04c44f88cf1041a31c43bd8a53139a10c45db835f0232023c2768b2108de0c741ee849f18120174362413196260466045831d022e149c58b85ad015a2acc3e58b0b0ea221540de89f10ef627342488cf1111625c440a881b064a2b4c0c386c4822f022c3338526815b02b44f6808a815b045c051852701162f6c16f86510cb60b6c16a81bd162e38a436b8ec10336) (q (ReplayFast.packedGroup 6 0x26e1be863511b60a94615809b04260e6441740e7918a075c58c8ab316161d444e6888b162e02140c2803116220c5c02389ff14a6284401385b91652029421d8239115a302c218837d04260a940f840a593fe08d43e782e10af22532042cb17142a075c58c8ab316161d444e6804713fe2c3c5b7822914a6097407388991136167c2888b1309da00c4588802702222c5c3e2843b06fa1cf431b843106be28444b880a5091215ec28f85630a3a166c63982f101f2291c3d48bf907be1b8c04284ab04e206d443281b303d9039e46281d716322acc02389ff161e2c2c3a889cd16de08a4529803116222ca4052857905e2165a052cb19075e0292013c0311622039c18b8b15162e011c4ff8b0b14a6233c59480270af2147c28e86e305c9009e1318b0b14a6011c4ff803116222c544678b2901ce0c5c58b81d716321f140ee80a5018e009a131cb0b14a6011c4ff803116222c544678b29162e039c0c2831703ae2c645598751139a284439b80a50efe1ddc58c82350f9e334c3d386e504522c9c57282a512b20dd40f841dd9616294c02389ff00622c4418b81dd0e6e06f42bc82e483bb0cf429e40e783ae2c2c0238b0f01ce2c4c58a88bd13fe00c45888a5716522c643e280a50af20bc42cb40e783ae2c6458787c5008e27fc2b081d716322c3c3e28b15008e27fc58580e70af2233c052cd670efe0292073c4ed03ae2c64585834b161e1f1458a8b17008e27fc0188b11119e08e44b8896f129a147c28e82f10dc6098c17340a596322acc6b387771845011e0eb8b1915662c2c3a889cd13e2294c508835300622c4458b829f086208a44b88489008e00c4588831d01cd011e5878317030a18d443a8b15119e1cdc5938a4713461b1466b8e29120a02941388325093e0dfc50e8a21008e2cb2073c03116222c2c3a881d716322acc52989f114221f1458b8cf101ce0df42dc8549027e15641ce40e780622c440608b1703ae2c645598b0b0ea227341af829f12ce08a44b8848914a627c458a8737086200c41a98a110f8a0b942c08a2d119e2c9c1a381d716322acc67880311622209459088f701ce2d3c34987d6808f011c0ee43bb89121cda131c08f04c62fda14fcb1703ae2c645598b0b13e2294c1a9803116222b9411c8b6f0c6e08d43e787cd161e0c5c0c2829f1bca31e4593882108ad0ee62448c20875f1f3c4a643ab93e2359a1cec0c10a021e8a1ccc2350f8a397a1cbc77710c50e4627f8d42870f32cc58f8130813b201c04e435380622c440df81bd1616075c58c8b170ea22acc4f88a531ace1cdc63f88d5162a334c1be8c2319e2332a1a5c35f0ea22acc4e64347962e05ec2ad85c286730894221433192560c0a16fc5bd05bd0bde24e8b4885bf0c7c69041e383aa2cac23741e181820baa0eecb1514a61d440ee88e314d2078c39981e10a6a1eba16ecd1d0ed10b6e7a7893c85ab27cc59942d39e2a2b9a167c9ff1acd03e6585886701f2077c39a42cd911a1fa2158cb17030a18a43f188211a4507ee5d3893483af075c0188b0b16220c7406081fb05e214ea0fdc9f114a62ca450a8b1683af00c4588831d0182075c178853a83af00c458881bb036e2c5c18e80c10c4e25b400a852306f629c4447861103f6075c15e850b0cae2ae20fdc1f903f614fa14ec50b0b6d0a667438c3f02463abc75884ad0f7a12c464a8b8e801321b4004428d86560c74425428b8236347207bc0f7194109b678e826c84f3392c58a89831c1219fa040cb131c6a020213bceb9098d09d64398f4484e718c479b426f968e2662136cb471e6d09a6753898a84af1dac4a4400b80162522126c66f129109267bd893e848f3dec4a142259ef61d92111cf7d127d08767be894284373df43b24215868e16341a88d3b0ece349c6b982c31b722b446e08ea71d7a31945a38f351b12340471f8e551b8a3a3c7518eb9187a3c747988f490eb219b4005894912aa19fc3408987131a2744346844b06723e9a08cc5b9023107ce0088bb483e318dc69b41e78c6e175431f41db90ee2f3a052cb510149071e00888528367086c586419b90262c320bac40b081105a64418b0c82c70b4c15841618bfa2c620abc3b3038d052e14c8b0e828b2cbc58b4139847e0582098c08b0e1504961cb89d4822706b43a24111801a0e72049c7211111024633c8c4081171da43f7407f93fe170a03ec07d05fd01e6340898880e323143f4403182262c5c2dc80911616294c3bd84130116024c01880710cc201fc5878629030a044411a87c70f9231e469c89ff13e61f8c03c8895053a0cac6f28be301de0c0c0288268822319843bd885517ae0ee44d5871f0dfe34e203fc0310116024404980710cc22c2c3bd8ca310aa1efc250872500fe04c2038c03101160244049843509ba2c5c0898b0b00e22c3c3148233149a0e6462540718062022c0488093086a137408985b916161dec651804514a6104c42a87bf018617dc28180591bde35c43818c31024a2c4c1d583b10272044413c8dff00fe208c038860d0c2216fa089c09116162c5408989ff0f41044e0488b1702262c2c58a8beb0ada00c2089c031011602440498b0b162a2c3c3df81130cc233f2089c08b0122024c58a8b0b006210d45f58a73161e024458a8b0b0f7e33f204ecb131c6a343a048c0310122022c32e80928123024405880308123) (ReplayFast.packedGroup 6 0x1a2c2ee834d09b2138a345c6810d7e138c1a6458f88ea1f9446d834d0bba138c05b8cd489b3037c4704479960a2c5a1a6c8cf162e0df446c8b3e858711e401382f104762a0c5488a9517860cf45dc8b0d069a11e419e8b0d08c21a2c16184d9161a0cf4178823b05d50b0e58b8ac905850d36655834d09da163a1a6c08f05e208ec5f9834d08d9163e62284ef160e0baa26cc0c70e0e163c58944798ef62c5c548847911b22c1469c4479804e0bc411d8b1715920df454886370d1a2c4c34987a10c4a2b6c284847909b2149429185dd01ba020c5ad8b0c8d272c1458b468d962e2c141d2468b95221984345824f18091a2e4348b0c8d032c5c5648637085a0df42848cf28cf3023c182861b050101262268048898f345c26346718122200c6e04561917626ec74e44c78ac22b9c263466f8ac2131e263866e8b6336ec2d8466f8436110a013c027161918366d4850f1ab6369216dc2250c1a0b6a336c9f7167118fe3118ae681430284380463d9e522b9a31dc6b711d918e60138b0c8bd302642f48d048c632c6430a823b0e7d188e74d86891b31187606087a2800f1e3400341e3811e2a7430c81e2888f0fec2234299962a2c4c3fe8e871b4e0a62308cbe10d15171672587ab0b8907460e981d10bde32a2304c55913a2091c30484428c1b3c5457343d38ab2091c1e98609844a158c78a82748c0b34045c9842683bb1f4c0ee83008bfb233c4ef80e080171634005459f8d123a6c57780910b3d109e21385f78d32300c5af45ef83a632ec15f42d398ca0b4a2d8caa50b610b4e26d82d28b8b392c58a85350a6e3824577459b9c962c546d4859a8b7f346446e459f88c636942cf45b788a20a2c4a28d1d011516d646c85cc8b63263463283388b3f319475184db187e0b4a287c77d0f710b0e313837d161a16e418e80590a12143a134c2c3104e09a219ccd1704de0ce204ece4b01390ce6124855b0671166e46e8e090a5114862908e090a4d162e34482c28aff0d7c7094565837e359c58544c79e86158a169c93b13a2088c221821b05a60b6a194c42d10f50b1616282fd098d07ce00f800f03e50a76194862f0539091e7a48246843b3d2410e42db9e920b6a2b1cf490eb115867a3821c8ab73d1c16d45599e3e3cc22a9ce4117b1088e7a7822284933d3c1244269901a09a229dc68104d114de70589868a6b20344c342c3901a2622045c08b058514a62a98afa8a4f154c74845219b8a3a4228ec30705e2211208cc1191619079e4f881e684e309c458842cf8a360b3a1a5c34b16210fde1fb8b14838f003c0e34513897609e2288cdb90d3a09e2287cc890d2a12541fe450b9396293c45845038c2a08cc7328c3b059d13a658882710e2a1e8226ccb17027e11e2269cb1915562b0445441179c96045c58a44cf91b6059c23344c78a5226f44db4117822e048a1ddca53077512ce2848059073619c2258cb0d162e16b425580b500a631ca1f4c9f111ea294446289c707d21e0452444ad851235fa255cb0d162e05ec22685c2893b021450f812289272c3458b8635030a0a24362449198262c32242cce3161900264f0800888df197455d4433962622ec21944639d361a2455240e7894a039a22fce9b181d104e58c84131155112e58c89f1115510ce66f8b12885f27c4567441d814618d4760441397be2282208c42f0925102e58b837d0b72236a204cb8f07b90ffe4fa8cb8868b3a6c344834487d31e0c4648a3e87bf27fc4f88687162d0f763f387c287b31a245b242a597760a921d8cd1d161638d458983d91ab20a8c5768e04873300641cc43af9c0212921cfcd6b1a3a35fc3b68b0f16162e8c3b8439d93e22c4c35c89c7074a231430286a909110e66587802114362d8c6a9439796b221e43bc8775068105e65878317045a05e206bcb1101ae2bfa1c7c43309b2134a1a9c5ad0cb218bc686434b8fba1e04422433b961e18d450d42c18032006c4c040bb9626231452b8bf0811b023416084b301750aa658a85b900ae0ec41c742898c6a08b418b81850552371a033cb1500b20a240338e4685cb2abc19d42d596f6317a098cd6b1a3a1da46b98b0b0262117c6808bbb1ad6323c68082a58d0630a214fca57072e0e92139c42d011a127c235427190ba098e3bd84a084ab10b41cf4229846a08b435340d3863a034c12a421380b616920f8cdc116ae074c65d82bf1a0107be32e8c3883bb0d0437941d78c3e3234231409d813a3a3a042cf47010906d65c78d6b143e2df441d86830ee506ce78f82728247392c58a8941094903e679489d081cf3d1c3de808504ee2b9a04dcd1701350296529881c81373d1c78e8f31010b09bc1f4404782463c747988f49048e110c11287591e8609d46fd8dca806326ec0f74027808e27fc0eb8027109200c4588802703ae2c64585895b153e2c3c18b8ab3008e27fc44f8a530ea20b5459480a4804f075c58c8ab316161d444e6835f008e27fc5298a11162e009c2dc8085030a039c58984ed013623645d480f903ae2c6404d87cf0f9a31e207cc43b047222b4605843104260df40f8409b80622c440138b17010a061418b804713fe2c2c52981d716322acc3a88a110b722ca404d8b0b14a6011c4ff803116222ca458b8185062e075c58c8ab30ea2284401385b9087608d43e280a512d62b9431c863b054a37940f883731071))) (q (q (ReplayFast.packedGroup 6 0x18dc0a789f117d6294c39b833d01b10b6e1168846858718142138a7d095a2bd206cc4dd011e033c1788b1707220c7406c88cf0dda1f5c593817b089a0dec46d4249961600c40038bc3022727c4491811312c60eea0ccc8bd019e0bc411688471a5104ee49d89d104920b6c2214117862e124a079c501056503b6010801d1e2a372c19c408d89ba2fda036cb5d15d22b6403683028063011c08b80310af2160c2b880470ca2196c0608ac9162e18dc58684ab063a1ad43ab8825056606040b28753170a350c04c8533033213e40468c368063233c02380c116160bc40038ac9162e2b1c5618bc30c6e27c4529880f161a2ca42d68597053a0c7404787571afa1dec17684b1104a299c11b8539056639e4280813315b22c841a98053086220bc589869519562ab419782c30af6280c02280ed01e60d7c01886fb02750b0e58b850106ea1ad42a484f102be298a03ecad900f90aee071827a8567108c412838080cb2c4c0198a570a72019445942ad962e16b428f832c854b0ab4341873883b7297c496863a83af35ac30f82a503ad073e1da8a2c81070edc1da8ad9123e0e4c04183e2822f10a426e8663145e0edc1da82671619039e0648a36808f011c58540499622245c5ac40479786001c0238d351d0d011e5e180071a6a18dc5e18ac9000e039c7628b1116f20aec2318c65161a009c6b58dab1a66163416e869d047a36e458f8ca1196604c44ab8e9b0a76136c0238b130ffa0e3c58b8a151e5227c44ee8049163e009c65981311ad62eec09980990eba35fc63e87730a1e188c49d860908be35645c78c25183a1a844634049822e2b2458b8b0d01ce2f0c5888a1513e227745f5877b14ae16ec31b837d0a12016448a89191222123436580930456027c18083210cd2076c0c387f119861a5c2058a37039e15f42a08048822f392c5778da50c4624ec304845f1ab20acc2e58a31060e214442f80c50276222c44a86690ff20e7a023c38f161a009c0478b1f194236ac6598d3302622c5c50a8b110ef635ac74d8f2905f23c5468e8beb1686345c16189d105ca14e41a98ad7177635fc1cf850f1d46011c3de8e07022d0e3e5868027011e2c7c6508dab196634cc0988b17142a2c443bd8d6b1d363ca471b8e3514ae16ec78a8d1d128e345c4e882c305ca0be429c835315ae2eec6bf839f013a3a8c311804715ce12743de4353961a2484276808f19f2059449942f989da2c4409a88a70326322a172cd170036007c1518dcb0d36021404e863e8587248458b837d0a1212342f4809f096605ec51b42bb963e2de465080271b5632cc69981311ad6163416e823d1b722c5c56482e51622039c58f8b7919422c340138dab196604c458b8a150ef635ac2c682dd047a36e45638ac312b6375c16182f9057607f4533893701121cc472581cd0f5626fc2df42e59d0e19c46208553195e0e7a161cb110ef62b1c5618bc30585039e58880e717d50b0e67280870ba620ac28b82e48567009c6b587f70fda35fc6cb8d1e81cf36ac58680271ad634cc2c68bc316222b2427f80c31966320411e8db90d3a10a458b8637164239ec57a84dd011e1a2458f80071d363ca45638ac30ef6233c5bc8ca10262255c15986df02ca0afc0bd8d1d1e2a1a6c4078d7d14a6372c2a98e8714ce19c46dd8463094e039c586835309fe030c2d683a3124231ec1c782ff0c9e160c634841081cf38d4018850f10963a8c1a287f71a2e35fc073403196260c1c428885f19ca090c01842b3904a2ba41838baa837333942504165961a2c5c2d6851f030206e4736416381861374081413b96261a1452f8cac800f001c0b288cf1629001e5868b170276001c589892118f629fc58b413b82ca2c54548813b1616058c586823b05e203043d082ea82c71e84588413b96162a4419e8d66810f390c5884007885a2c341618b11000e03140b28b1515062a4454a8b1715862f0c31b80bd018602fc46389c9079a297425e89c517e60d7c58587a1146229fc435888f0d9e285c1b2400796160b0c5e18b111522059458a87a1162e146c01689f9085a297c54a8ac7158618dc586834d000e13bc393856713b21c7c09d88930982307c22a81630d0a0fbc67280868277059458a82c317862c4454887a1162e146c01689f9161a0d3454a800709e2159c39384b509de0a744f1842d0c6e04ec58a88f91add04ee0a6835f111615bc44a8669030e33d45c2847b1531001e58b8ac905862c445488165162a1e8428d802d13f22f0c1a6829d14be2c9c4198a9513c610b45418637000e2fcc688808f085a2c5c28d8bf3052211b41af849906ca0d1c28082c908e2040418282fb0066154467d4007939e26fc58884c11126297c5638ac317861b7460f8163008a24a434282b319ca0404435884b0276001a1a6c92118f636fa161c165162a2a4458b8b0b01820bc411d8a57161a2ca4582893105d505965858b1706fa2a441618b11017a14241a68b0d08c201640ed83f117d60b0c5888bc3017a2a44586846103b614241a68b1706fa01641f883fd0d022a5431b85ab0a3633843bd816516b20c0c280808f007e11e41958825018a12f437780fc88f32c444258a31060e306a1a6cb170b722c32161c42d05862a4423c83a51626009c11d8681162e0df431b8d6714a6163c1618a9108f20e94589802704761a046b38a5308ea) (ReplayFast.packedGroup 6 0xcac0a980b50225046e2fd85eb07d903de3bd871f0e420d5400380f682271dec04783a5162609ac3bd83a516261f54003867d01ee36fc21c8b1681ef123c4d283aa81db023c06e883515b232fc21e8b82816b27ec4fe8b17112a05ec168867d05ae082a035c17b162d01862d980590faa023c0768615005a01842d98059018a02d45854061961602d438d8b1702f6146c0358061060e0c1417d80f70bd6038c08d40f7962e146c0bd86150b66051445280df01de15542a782bd089a1b4c5958101004a36fa030c88500c20fb2076c08f0b6601643ea80ed018a03dc003816d13fe2c5c0bd85c301d62c2c0a4820881db023c2d980590faa001c0768b1702f6044c30c861b02da27fc1c185c30c5e153c5f681491615038e06680e30da5046e3a98209067a0a32089c5b300b22c2c05ac7d5029202d207bc5b300b22c2c0a480b5825602d419e851c81db001c3ea871f0e4203b4762871b011e2c7c2d98059162e05ec07b896712b616844f28d7f0a123c5448d816d115a044c08d8e371c6a0e6c54683d70d2d046e794801f0036372c3448e9b1d0e35ac6598bff069e3284145823d04ae321453e861f097619fc6dd898d132a0a8c68e876d1a6631346f186f11b5607ac28784a508c60d14311857908be345c1e94113962e05ec02c83830b8618bc31088850a9e0c1c1828bed051a1dd458540f7800e1f5420940ed9352104a06cc12f0a3901862ea85eb01b9017606682ba80630bc406c4007962e00c400388191619013e0038b1700622064586402b85be068c41e4007800e2c32005c1d71615001e56480310c6e2c5458b837d000e0ab443b850904bd001e4f8800711b200c47268bc3005610c411c8d6b01ee38d4659806100162b4457c8b0b159227c40278007190e1a2474d8e871b7623645e1802b086208e407b8b13194e23d40188b15162e2c342dc8d6b105e10ac762837d1c9a3ca431b8197067a2c446d682dd02260b6c6bf8a7d03e2118c28485e900b20c7463283f3121e17cc26d80ed00b9044e58b80cb0dc62b640c08ce701560e0a07bcb0d0062334458b402b91b200c401588d9004e35ac6598060805700ac0058af880573c540188b150a1200aa005c0271ad6002c1c68dad04fe2c2a030c58d190208f46dc8dad04fe2c2a015cb0d0c6e2b2458b8031162a0df46798b0113e2013c0038c87091a1a2474388d91d8a393474d8f29178616e404780f70056013c0138031162a2c5c2dc863715920df46798b0109362bd46e58051163e0fcc5c38b131a3a32cc08d402b8b6200ac20384ed1b822b4471b83c708d232ac0898b0a8057009c58b85b911b20df45898e35194e2b446e08e611976042c1f5813f02f6102c0f280df01d60a0c10280610055046e6998c811ad637ac2108427194236b438d83e881ef1a2474d8dbb131a393458a809108c616c46328dcb027632ec028862307e636945c38b3481b30c1c2e58b0a809f18dc564803101ee046c58a8b1706fa03641228b0d0b720164214818111b6013c1c1802b0409013e58a84fd17f6125402783f6823700c458b8819161903de31b8031162e2b2458a837d01b22c5458b8b0d0b7205ec64f813f11b600ac22640d98882122a05cc0271ad634cc6d58e4d162a114416e8425007229f46dc8af915a207c42d84047938e2f52018c9f1008e009c6b58d1d06a20d3c659811b047a2c3418e8b1f159202e425481d301b200c458588cf01823b1417880071d363ca458b86371a66023c24d8757049202e424d808f00622c2c06c88cf0226001c5e1889f0c2e326413b804700022c340138ac90eae2fa40d880b90936023c6598d1d006203646998deb1616233c08980071786227c30b8c991ad60d441a7811b047a0c7458f84a90046030476282f11d363ca458b863714ae24c46d6853d05d61f5c34e8db91afe08dc53e82b30c0a255c07b88cf1932135c48482f681ef3a1c6dd82591d0e35ac68e8351069e046c11e8db9011e2454484819911720e7c07b846684b326d45d98727123a09ac5fb825917dd09de58984ed06ba119c4bc897d136a242423e42499cf22fa41248931169236b429e87d70d521a746dc8ca104d604c41cf8e3512ae2e743be853711ba118c63284db01d9092605c80311616233c08980071786227c58984ed06ba298a05cc047004e00c458588cf0226030458682f1162e2f0c0478cab017235fc11683170512037441283028173011c586831d104a092406c8d1d16162c340188047000e2b245e186370171044e4b88a8f12de253205cc0271ad60d441a782bf150a095c6d68db909761d5c18e86891d8a3a6c58b8cb3023629f4680895702263a1c6dd8d331bd609dc18e80271ad63ca458b801f054605ec41d8773033216e41e1861d0172102a13bc53901e639e400781b70fad0666620846318ca02740cc4249961600c45f540d993e2036201cc34f047a2a1401c8aa08333188c26d813a81b334741a88047004e35ac1a7825701b238d45898b0b006224c46d6898514ae1cdc3bb877f117a32645648b0d033235fc69982f104921374067808f09be1ff421486891d0e001c74d8f29162e2f0c2d08cab0d6611b449689271202126c3b0887f1c962a1455089830ece36e46dd82c3107612dc577877308c636945c78ea3068a1ef426d827702750366124842909ba011c5858b0d0062)) (q (ReplayFast.packedGroup 6 0x1e3416741e380da079c1448b0f03f6013c585802100da078a0fdc1331629079e58c813303c9078e467887f05460cdc6a381e314a627c41d5877f0eee1e2c4318c7704ba221c30b82550eb5078e4f88a53162623d4448878d0f1619045074133826618720f0c007161d07363bd833d00e906264b38b1881a32c643ea813b147232d204dc615085a11b203ec2371632197c30a852d085a180203ac2f103c101b603a806d12b6199c58c406d80ea10c4036807d0c622c5a03ec075086201b40de8b0b1a8e351410f8c3305460cdc4b78971091214e4178808f00fa2c4c52b88c513e2280456d81fb040615ec0c4807500fa2c4c4f88971161625bc2448a0115b601b421888c514ae0bc419b82a30a7206f43da8d471a8a087c61984ef09ce13c40e681e30ade0c7c30b80d103560c843a38b31163a2cb443f8a9b013634841d683b303ce0b8a04dc09b03ce3a52068cb13118a2c2c52b897112de12242d080d104b6289c35885d710fe016c315882d0a1a2a6c20683f8840701d403e8b1313e225c4585896f091228040368431118a0bc40de8d471a8a087c619820309de139c27881cd03c60a7458b420393e210c458988c51616295c0478337054614e44b8896f0912351c6418cb506be282c509879b0e8e190445785a101a221fc20685a502a2016c47f861283f7320c2368cb506be186430d848306ca1e6c3a38641115e1684068887f144e016c47f8e23162a13dc28341cd95b627c45858b1314ae25c44b784891a8e351410f8c3306be22cc321814d0f321e6c2d08a0f15120984347887f030e2f9c58b862f167901f60478337054614e42188b0b09da080c3398cf9029e294c4f8887f04ba0d243a38b170b420c2c56c87db00f9062603a80db163210c403680cf14562c3c027895b16320a8c19b808f0a721374236861707a227c4104407580da06f40c4806d00ea27fc4f689f100e906264408b0e80eb030403686671632013c03a40a585e20c7417640759156054c3c8406d839a198c32f80a50ae215a42c085790cb6194403a806d037a203c5878317092501b65898b19119e03046a28d4716161edc10f8c33117e0a8c19b808f0a7213b40c489f100da2bd41ae8c01083210dc5fb406d963213b4013808f05e200840fd8617155a2aac03686cf176507ee58c88a9113e08d408b40a58cbe2c640e688cf05e2196c3288b0b1a8e351410f8c3305460cdc218895b12de25c403a808f0a72078c589835f16fe0d74492867319f221fc30c89cd13e20294591879706ca29a419a8a190d92142c0608388839b07342848b14839b2c542c08acd06fa2c5a08bc637000e0e6203ac6630cbe2c6403a896f03f501d633188c50cbe2c642b885790cb619445858a57037a351c6a2821f18660a8c19b8117161e013c107865f163206f42bc8571022e2c3c02786630faa01d44df895b039a10f203ac65f163206f458585790ae2045c58787d50182013c17888c50cb6194452b8d471a8a087c61988bf011e27c46be8a39027629a40f1807515562ab41af85cf1959083e107808f0a72026c4f881fb086225c40f1807507720d7c474890109de22bc65a879a841f06f42bc8571022e2c3c32f880e8137009c6b58d330b1a2c5468e808f048a0cdc4ad82a312ce14e44f88b0b12e225bc58b8b05041e1da411e87671d8a3ca41dc8adb0d123a1c74d84311c961ed40de8d471a8a087c6198a1f1e2a36b42888db91b7626345d886510cb615e40f18117161e35fc0278d9b01362c5c6b58d9b1a020b0c53e8d6d1afd026e03a80911c6a118c577809a848b27c4060824501b6198c5158b0f009e123c3c88412848b2c5433381fa8137319414c809a80eb351c6a2821f1866194432d81e306be0cdc1518539161627c417884ed124a030467c83db07a2120c084823500ea2e62107c95b086227c4067866314561374587846d196a013c1e8820982761e420fdcd451a8e2c2c3db81bd117e27c446282f1041235146a38b0b0f6e06f445f89bb138a0bc418e81fb08262dcc33a8aab10b1082618e89af136a19d444f8aab155a1b3a0fdc007196e083a03ec6e3126601f20b4cd6b02d10036006801505c507c60f28667161907960d881e5162a233c060823b05e22c3417583df165107965298b0a83a311b45748073179906c658a823b07be1e8458541a38faa2c0a0cccb130d723a120b4cda503a2183206dc169087e198458688691616036c58988c5144a065a06dcb0d0cc2036c18e8c2f036e02f40fd41698cce2c320a9cb19000e123a09dc13b1631051611e85108277001c504412f96321f54003895b082502de05b80b3050503b60718b11004e023c17880ed01ba185c4f880fb000e046c3ec88a91616294c43140ed93e2038c588802705e2023c07d8007046a046c0718b11004e2c340768111162606ec02b82f1011e017405a820515b62cea08dc6170a6103b60718b11004e27c4178808f01f6001c08980e31622009c586823513e20bc4003811b037e2c2c1d280ec8237038c5888169162d044e11a86170a6103b60768b1281d7246c4b8841281c7018458640b5816e02cc13d406180c216e458b4061800e1f54013806107a20164585877b016a0c1c28e8bab01c605ec58b40e3840203ac07b811b01c502d602c802700c22c2c3bd80070faa0f4404780dd00ba01ac3a9820116d2) (ReplayFast.packedGroup 6 0x193c5ac81a302c62c5c2d682bd01aa061c0bd81810cd20c0c29c8c97082202c464140d58b8627fc2bb8c6901a1032658b862702c902c61ab82fe81471b6c58b408396162174472406380c608d40418b190cba168c58b408380c613740518b0f0faa2c4411a8ae1038a198c51a8083145d028e586874300c608d40e380c9014613ec58c40a3846a1f5449c8b16811b176c58c4063811a2c3c03180c502fe2c32046c1a70c6e03140038b190cba10fc22e852d09fe02f448f879e80c726a406280c90296018c047842902c202340a580d513562684585888d103e185408a408d811a278c48d8b170e42073c0be406380c604f40a08143034e18dc27f80a3092e2c5c19380b10c9e069429c8ebf03a9018e0c1802706be018a0becb110cc605f20c1c14b13521d0c39089e3123605820becb1105e21842031c0d513562684585814b1626297c2a188b3022a058404781a7000e0114064863709ba10a43fa846d0936018c11786031619045608a881e82971c7c3a141158cba19dc21f85ec81ab035458b410f8e361d0a06ac1a709462c640038b0f09c20e8c31b89a9018a1d0c38f87210e36062c04780d502960d641ae86d9123608e44f1810f03e61bd408a414b834e128c58c8007161e1d0c390871f1352246c546889e822b060c17f410f83162c3c181806302fa1bd46648d6318c20454087814a831704d40c5416995de05a20d3c9a9018a069c38f8721043e091432e84ff0f3d09164d481a70e3e1c8410f84cd0af622744fc8b16843f317458c41a784422c320d2c1a7034a0c4a105c0c30cb2141458d41ed93fe2bf20d6cb1913e2054a0bac1ad035211244698721135e26b427781ed041606b40d4872111a626b44d784ef0892068c10f830b162e09144f8800702a61f542168b0315622bdc0ba424598f629fc58c421f9c22244c1ad80450e5a023c3f5420b91ce2c5a0f6cb1314a226fc1978b17011e239c0d187eb008a169448988fb085e22bc58c835f17e9068e17886ee833b2ac400381a282eb29fc58b40cd963227c4546813a8167033405982048227023c27683a712422b62069c0c1063a06f43eb8c7b162d02ee0608824812b06f40478515015a0d6437186c0809f0304027406f837a06fc1d58b0a809f034c0278a97046a25c44b7802b0862233c1248b2900de025458b819d0fb62d6a04ac737089201d2037c96f0056013c54b8971119e0924594823505e210c4589806f012a0d7c6568901085e01d204acb17046a1f6c04a82ff0616015c2ba8b6080df00ac54b897112de0eec585404f92e225bc01589f1041610c44ad8113046e08b4587804f07a207b418e843112b600ac4b78971049208b4587804f07a205d446789f116520bc42e486510cb615e405d821f06be01bc39d8ad8843f2c4c47483b91615082e1dd8b0a83db023c5c18b5a82eb2c4c46782f101c610bc480861d195a1404099c35f1569044e4f88027023e023c178827d0236001c70c8b0e81770bc40478b130b6606f427789c70f260b2410b806b040d01be0de897112b6023c178802708620c2c02b8157123605b42ff827b00de0c0c04782f1004e095c035805d0b66082a015cb1503da00ac178808f00d6008c00f85b3037a009c05d861704f60c7422b40bb817600ac0bc804f046a009c08f89f1115902ee0158179162a038c0f681bd00e900ae0158b0a8087253c58a85b315bd00ae013811f011e0bc44f880bb0056235c1248b1505e2256c04781ed13e210c40218e191629010e5878043161e0c2c0de8027023e0bc41d68ad919ce04ec03a40438226010c02781bd05e213b4271840308020a4c16382b90c360f445b3830f0cb60ba2021cb130d62010c099841682272c542d98059168902ee142827b045a07840894043817620b445784ef06be010c468402b8492009c58a82f112e207b44f8896f091216cc08f85a106421d1c12286170c36087c4e68a11161e0d7c11686ab00f60a0c43b802b02ea2d140288539060630ac5a64245811e0bc4013827d046a336c0c38c4c805718cc01541ed93e2256c58a825712e2023c218824511b2231463c8b1309da092412c8b13011e2c5424f853903da138c58585cd07c21ddc662425984aa2c2a122c97112de091212bc0ed02f109564628b1312e210c44ba857f1a5509265298b0a848b2534585421f809e15d4456420f96262c543fe8e4b1c6a3a6c56886890a6d08262728af680db01b4586415b996a056c50241fb847607ec58c4203923607fa0fdc235045a078420941e782b62fca0f2c1d117e501b60368b1683c72aac58c406d80da079c0f281e315ea0a8c19b808f0a7213b41ae8a631a5627c45de406d83ca01b458988f503ca2c2c3bf87770b42079c47381cd009e08d422541e783ca078c57a802700da0bc458582a3066e08ec31381e703f6078c57a82a3066e023c30a84ed1d1907ee5898a57118a07ec0e685bb118107ee46283371a8e023c2168615106e3294322878d0755079e11d81e500da2c2c2f885230a4a1b8c5d08a1504fd07960f18af516160a8c19b8d47163208ec0f38b19047601b458582a314a607ec58c823b03c62bd40368b0b142a073405e8b43059e079423087e50222057c62d41fb9626231460f81cd168629040f289010c3a142402c82ae83cf023c29c8687085a18542c3809b08d62c4c27988c50c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c3a146c61519562c62145c2f118a9097e51280d483ff001c0ff407d8862097a03ac075162100b6016807c81db03b458c4289805a27b2141c02d0b1109fe0138c4e84ef009c6284267805a29ca130c42d005a28ca005c0270015047e013811e84bf0d7c4b98c8284bb08f434e840e84b7345c105c9950416156c10dc21b088509660138bdc844b009c6b5858c84370894016821a80cb019458c4117822e2c6212ac2551631013e0278b1884af256c58c402b80562c62071c0e3163101be0378b1881ef03dc58c40a3805a028a075c0eb1631092601684c6848b0b5458c424387a22c6211cc2571631001e0038b18845700b4337422387562c62110c02d05a5087e016859e843b00b410e4215805a140a105c02d044507e6016832883ef0a7c58c41f386962c620f4c27f1631079e5248b1882c300b40b041e599622c620f0c02d0d0d077e5f58b1883b300b42ca41d591ea2c620e8cd7d1631073e4318b18838f17fc58c41c5805a39920d3c9cd163106967318b18833b00b42e84183805a15b20bfc02d154505f66738b1882cb304458c414984562c62096c1491631049e3b18b18824300b422e411d8cd22c6208ac575163104164b78b1881fb0f0458c40fb92e22c6207ac7df163103c64ad8b1881ab27c458c4073955a2c62025c7dd163100c62b28074805b27c40398ab100622c2c039895b004e00b4047861506921d1c08f8b11033a09fc58788d711aa306462485db191500c66ef80f1005a2c2c52980731562256c013861513e2377c4e6866d0e560d7c0188073005a2ac458589cd13e2377c1af802712b6023c30a823b01b60bc407d80d511b2233c58a8ba91a1500c6588819d17d609fc3bd8b0f162a236446b847504662ea42ed85d9162e00c40258abd193a30ac1b9899715c503564f88a53185a2ac406a83ab160e2aa442381e081ab27c43368c2d147e07644d7404b80e6256c013808f0c2a03ec06e8b110466012a039c073005a2c2c5d2827e816303747074031805a2c2c13f88d711aa176c46286250ef6294c4f8830701b200c444a829513de1d1c0f481df116e0f3c2b585c10d8d02b606e83a88137023c30a82f101f603041d44073804e00b430a842d011e026c01d846d17e62c4406d823b05e203ec060807303a21bb41ce8b0a813700b42768b13161a2314694809b005a2c4c46289f1032e2c2a04dcb1104760734585406594a627c41d5847519ed018604781e480970674587404980da36aa01dc1e708d900b6586803b00b216cc08a8b0f005a14240248b0b176202f4044860f0c2a0184025803b08c22c32025c0e905fe21dc6a1804b0606389c53b404996160454587802d161a00ec29584450b660eb4284805906ee0ff45d887d5098a389c1af8af300021854092806116262d542808a53011e24bc46781870d6619a4022889507fa2c4c49784330aba1dec277851d01f900ee58b8165161a009c21680bd0076183c57b8e351c9607c46d58115161e32cc58f8d6b0092328468e8e8702622bbc58a8b130ffa36940588ec5117618544958b0b025a1a2458887d51afe189c699839f171e0f7403280c50ac20f0451888451d3639e422f886d10be127c57a8f290ab23c544f889dd04ea299c40b821480cb2c3405e803b0c1e0dec0b281c10dc2189c216861512562dac478813f03ee07e41b1403b961a059430a842d00ca24ac08a8b0f162a07c401680b1162e146c31385ad053a27e41a68b13117602b406a8501047e012404780bd00762c340b28615085a01944958115161e2c540f8802d01622c5c28d86270b5a0a744fc834d162622ec05680d506f60124047809b018a048408e83c10919026e16484f1161604545878b0d162a07c401680b1162e146c31385ad053a27e41a68b13117601941bd800116221f5404d871f112a28a467a8cda807703d406283c11cf2124429c8c0909e200ea07ac08f17aa169c15940ad86f6000458887d5060e0c141288b0b0a6602b40bd844d0a9502b6181809b018a1c7c2428a290519026e1e08149092239e2032c1f1162e2c34016851b13f208fc05e8b110136019406a80f5015a0cac211406582ca07c408a8b0f00922c5c586802d0a3627e41a68b15162602c445d809b09e6169c588823f01d220cc53f8627011e02f4216861501e6140419580ad121a01140328b0a81ab2c5c586817b0b5a009c047861500ba1d4a056c115161e1f54018409b961a2c5c0b28a7f005a146c4fc823f01d216b4024808f085a1854148809b093612ac019c501060600cc0824049961a04545878b15016207c40568b131176012458540ad83e22c440b2802d161a1c6c04780bd085a185449084ed01aa161c37082ff17160a440a781391616182c0568501029211dc23f804d024d05964ad81f1162204540ce8b0e82c72c4c52f86b70bc5052e06e81d0822b045458b41418a1a1c7209ec15508cd0456016851b046627e206ac44512fd032605888e7162d02c6051800704421f540588431087e104a058c0a304421f5458580630292030c4128391000e02c446c83a3076e0ed425c8b1304ce297c04780d5017a032448f40d5825e104c4cf896f12e228a45d681a3048622cc1af83e68163028c06184ff016219743cf40b184421f5458580630292030c412839109fe001c125812f082625bc4b884dd011e1e7c1058a290cc6) (ReplayFast.packedGroup 6 0x20ea05cc0d10086008c58a80b9011e185406982471625034e021816101a61dec58540d3918a010c30a80d313fe257c07384351b9d039e11981c5162d034e5288a3e81a3010c0118b150172023c30a842d007502e626e84ef09da2c4c4628977028226c2057c04313b60efc698842d09de1854047803a811b2c5c02186d904661074586405b8ef607f40dc404380b602bc0328b17008603540688b13004e138405c8b0b0ef607a452980c318fe23544d3847508b6023430b8c6d011e034c0be828104ca1b6435384cb007a0a2c19589971925034e11782291792266c37a40d181aa23140cb8b0a80b72c2c06a8021004600740328b170086016c58a877b03d2294c12783a511ae23544d384751626116c27687b3097e056a05cc065060e0bc406c81f301ea2c2c63c81e880cf2c5402c85b9025204d428082af00ce0fd446c814c815f2c2c5878065008606b44d381e880cb2c340218b0b011e03543bd805b162a022426e80af00b6019402140af961e001c2cc81a301c610a451180c30d4e046c1644065962e061458a86350552039a021c0431619012e05a88850b85010e02d8b1500b2010c58580d101a6034471b8b13015e3a6c0218b0b0ef63b1402d8b1501e210c4743808f0d1213b478a814f01aa088c5298065039e0954202804b093e14e46e5823901da1a9c6c08ca11e5202e2069c0d316261dec11188d711aa023404784ed00b62c54589877b01b20c6469a828d17fa2fdc032844b06b20f5420282950dea08a407f802903362c5a069c1ad161d03460218b0b0ef60752057c189015e089c58740af9616009c057805b162a010c19182350ef60b2c117822d16e208a458b81850b722c2c3bd80d503aa10ec5898617011e066c10084ed04f601740b5816f039607240148bc6815f0c8c0c4804316161dec02d80d50446092c05788d711aa2c5c0468487052d02be0c4877b01aa07541118a531626236446b88d508ea2c5c1fa808d05820a5422540438086016c5858027162a023c2d9877b1c320164284812d161e2bcc43080070b32068c04f82430c1e0344057887681a32c542d980590a122bcc430809f0c1e0f2a057c38b0f8202bc13e404380b62c540478043162613b424f80d5019a386458740cd800e0342021cb0b14ae231400f805b162a0224047877b093e033458780070b32068c12180d308622964021856f1b1e0d7c286864311663164361804506422c542d9805915e61202069c0cd035a2c3a066c05b1c322c52056c33105fd028658b835d06e6133a02dcb0d00b62c5c06a80f101a5016e58b80d500b6009c4678b1309da023c0938c7b16161dec52989dd161a2b6c06981050862053c0a4812b0d860234190811d0e8e061c05082d100fa127c4738007019a05b41af8113141e17640ae805d068e15f410340a19616016c0138b1701aa049c58680d3162631ec3bd88cf13ba2b6c2768431029e052409586c3023a061c082808d011e028402d8027162e03540938b0b161a034c0828b1318f61dec46789dd15b613b4218814f029204ac046808f06560c8c265867d161e0304003816d02950286050849f022e034419d40a198f6023c0508007027605b405680d080fb10c403e8673141502860508b0c82932c3418382f101b20b2c0d188431a360e64587832b030a02864ac80a10c1d04ae185805b1626233c2768027162e03540938b0b161a034c218814f13ba2b6c3bd8c7b011e239c09680070b3204ec0b680d1052602b456c85d905f21fac29c8045042604aa056c0ad02fa0a0407480a70152115a093c1df1615016e02d8b0a81a7054c473405b80b6077c46780d513ba2c3406480d3009603d4046812712120522069c1df161a03242b088cf01aa27745348a6700b62c5c3bd8183138a034c6728b25109a21ac473418383be2c340648561119e03544ee8a6914ce016c58b877b0bae079c0d788e7040601cc0f181d10d9d034e0f1889f0a6203ec1438b3080b7077c58b8a570ef6233c185876f0d622c3402d85bb0192060c473812d17a61584003808f048624cc06a81ad13ba04ec5338a6911fe078c3598ce519162c64185895b09da10c40a781bd063a0304069809300b621c20e8cce514a9060e2cc88e681fb2c540e88183119e13b407e801d00360064061808f0dd9060e58582a309c2036c0c18b0f03a209c402a42a383062c3c0e8803d003a006c00c8b15119e25dc277808f16161bb43f580c116f1060e58a89db119e0a8c58a88cf162e060c3bd8b0a83072c2c1678182854726b4545896508920a8c58541d184120742151cb15119e10b410a8b1684131dec58541d1962a074458a88cf162e068c5858b0f085a08520e8c8cf13b606244db84ef01fa0c1c00e801b007a140417888430ffe08244e5872d1616074406a8bcb14ce29a42698c46853f34e40184275919e2c3c58b81850c5208cc6138d5f077e331c27780c51686062c51d82b10535086e2ac821b1e2a09d42b1429d94fa18120a5c14b08d1021e17e82f3010d00ce05f8032848f008c578420985de0bd416240c7818e005448140138022005c104400d80260034588421d85e2009c41a421b84360874123429987622e3a018c0311621080e00382031631077644a81dc852b001c3514291800e1d6a0adc08f02b62c620ccc9c30331091600382448487185412140a18142)) (q (ReplayFast.packedGroup 6 0x8400c8199014e26fc7428045011a030c66081a3161d02465898b0b0ef6009403e89bf118a024203bcb0b0ef601dc390871f161a285453c407780ee007c00c80250152007c00c862706fa142404c88b481532c544678add01c101de06d8077161e02c40538b0b00ee2c3c3bd81a3015e02a2058cb79161502be2688ccc80ef0064053807681532c2c05487a1085a097a054ccd11619029e585877b0e421c7c4d58a78814309ec5ba828481373a6c59b8aa481232c4c166802481172c4c4628d03004901f6012871f12ba373a024c049084100a633f8b9d15de14a429a802880f3031438d810080ef02e4046406f962a2e3c290862280c33c54794824880bf001c07581fe80a33a1c34480788097347458587690ece0a72017c31d017500a64c6811a804b2c345858025005e07a458880d514a628fc014804b03f60732025c1f7161500be462802980522c34012802f16222c2c58a804301ee3864587402f962600a458a8b0d004a012c11c802e80972c2c529804b067a009406a8b0d00de236423a8b130052017c58785cd161a00945858a53067a035423a8b69036e2c4c0148b15022224cc0fd82f109da014202fc8d5022e0912028cb0d004e023c012841f0c2e2dcc31b8295162e061464d404b80522c54586804b162600940148b15161a08e401781fb035a01d2025ce19161d00be58684ed0052009406a8b0b14a600ac0e7810501f60d2403e8777129a14e423a85b48053009406a8b0b14a61cdc5858777161a00940ef8a5301aa00a458788cf039e03d2014cb1105e21cdc06082da804b2c2c04d877b14a6023c014802504760bc410e811f069200bc028885d0b221e940228109009623644678b15119a1402028c025043a0bc411d8029004e1854216806080970f7c51f402f89da2c4c46283df032d00966d5805f1afe01440138d6b04b234cc585809b0ef634747438b59005e32846dc87690ece12ec53e860512ae009446788c5162a39345898e370f5602442038aef1966162c6d28b1f073e0f646ac804b0dde26ac7628f29024d012e01384ed0052004c30a808f04d636fc216814a804b2c340138b0b00a23474699809b0ef62d643b38d6b1b561da402f8d7f14fa1814014808f14a628f451f83ff15b627fc4f988950346012c04584dd086a03fc5748103004a01da045cb0b0ef6068c56d8f29005e09646d58db90976255c5ac808f011625dc2778bd501fe00942168076809727fc58b80270c2a0f7c3138241047e0b44419804b01e501de30a808f08da00ec03b4025804e1854047805d110a02d406e8ae30a8e090411f82d10bce081c5f980251c3d022e7628e8719762ba427684ef1c6a26c44bb81eb184a3a6c29d821e80bf2c2c04d8b0d005201041de8b1480a32c5c5868b0b01362c3c0208b150b72061431482330c2a023c0288b0f04660f7a028cd39118a2c4c27680a100a22c2c04d8b0d161e01044628b1311b21732028c6d90535010602887a0805300a40f88dab162a026c58587a100a22c3c0178db900520964585809b0ef600bc2898dab14a62c5458b88cf03da3ca43d080270c2a35ac6998d1d1d0e2d64650805f1a3a34cc585809b0ef62d643b38769018a128442f8851004e1bbc0148259005e144c6d58b15181a29a446781fd162e3ca47258d6b1d0e039421682151afe29f43028c4100f20104062842d0c2a023c276801301fa249401d80b1047e03a2020cb131c6a1ff45778da507b23a1c0138b0b1a3a34cc65087671ad61da453e86051c9638d45778b1516261ff46d280c5018631f476280af00821024110405f9d361a24216825f07be06746dd84d1047e04a46bf8ec518fa310407488330082118c0098b8f013a049a028c23307bd00a60148b16805f009c6b582251a3a1da411e4029805e026c585877b14a600a42768b13118a07b40f04029885a00a2017c02704662c3c11f823517ca026c06080c51ad608946998b0b0ef6347474382d90bb204a44a980c310a2217c6508cb3070e38344368ec50ed22c7c074808b073e002c34e80130aa6255c5898e350ce22314287877d1e520f642c582210c4625dc4dd8cff01cd00a658685b9013603040628615011e2c2c3bd803b00520c1c3778843161e0cac0e28629030a27ac291805e80532c340138bf3011e1854236803b0b72026c06080c501ba09f4058834900a200a4053808f16161dec009803d005e0cac421885d0fd500be08c802f03261282053cb130b22029c0a181e0814f0d841b4817302d6029c0ca8204805302a4014816b1886072204dc639011e2c4411d8615085a04ac58984ed0076026c492412b961a2c4411d83df118a0a7c58540e79e2a039a094c23b1b5608d40138b0b0ef617646598ca1163e04c2093c3dd0441039e743850f0efa0f642c58c6501cd046e648820a822f06bc0d4829081eb001c06a81ad082608d401840e7894e096a069cb17119e010c1198615085a071410482cf161502e602180b9161a034c05780a301ea233c07340f58f422c2a069cb0d0172010c31680d3087e03d402180d30986098207ac0f5004627fc73540f581461e8458540e793fe2c5c314818510422d0c3bd8b0a81a7010c31680d30172233c070842d0e09034e05c80230086034c30a80af0c5a14e453b842d02a2181a069c08f0c2a10d426e803a81a334046f18dab00da) (ReplayFast.packedGroup 6 0xa430a842d03b2189c58b4023801a00a442d8b0c80430004013808f085a185411d80c105e2052a002cb0d001a00a400286671b550076586800d005206f432f823b014900165858259000201442168055004e185455a835d1c6a2614589808f007613bc1af800d005205846bf86891d36008400e8dcb000a008c00a8e871e2a08945868d6b1d8a297c03381630eaa1d846508a8505ba36e453e867f1a0236ec0f5898d0136319413780610c46028463e877280cf00042168615156a057c00680290b562c52028c06900ce3ca458f8001011e32cc30a8bfd004200746e58f1500aa3b1400080271ad608946998c810d3a08f46dc82791d0e2c2c6bf8a7d002a34746f58605188201444c689951c96074c0068e3515de36941ec8c6500fa02ba034c0671e5201bc000808f0c2a00340148b0d161601a40e083b319de02fc6318b13008a297c2168ca50266178a034c069162d01be0068029161a199c58f80271ad608946598c81162a393412e805900de008400e8dcb1e2a0154762800103a63a1c0138d6b044a34cc640823d1b7238d45688dc100a226344ca8d7f002a2c2c68e8deb00ee0f646328b7900e20922037cb150002023c01080230c2a00340148b0d09da0d741cd813d19b101a60008615001a00a453f842d1255019e006816100510056006802902c22c3a000c055001a00a400a8067162a3544589800107422c341df8741112a0c8470d400180ce2c5402a800d002a0efc3a08895162e0c8402a8015001a019c58a8d51162600a458689211c3613d40008a2c80cf0034586802901122c2a00acb0b162e01540068029161a3c5476280670112392c00a865f1b56009c6b582251a6601a46598c81047a36e43d5808b163e02ac650839f0b3605146d480a7131a34746bf8b15173e3a6c794868903c2118c1a68c65162638d40378d17137e22ec3fe80a915ce03e40ed84d504560a9450f871081570034586802901122c5432f8b590ef21dd40f7408b801a05840144069801a00a40b08b0e80cf00540068029163e019c0b08b0e80cf0034586805500522c2c0448b150cbe36ac0138cb302620e5c6504015801a00a458b851b0c4e10b4090400d9622005432f8b0d037a003411d8ba101961b841444015802a2c4c012889300aa26fc462808b16220bc411d8b0d00d22c5403a80c1063a00c402c8b0b037e06dc0dd82e713fe27d444685f9147a2c5c32b864d06820c4456d89b505fe14341bc867b00ce0fcc09b8e45082901a600a8b1301162c4411d8b0d00ea2c2c0df81f11202167200ac42d1622005432f8b0d04ce14ac29680d6802b02c430a8b11161a023c08f821d09da01a44ff80ab016a236446280b900d22c4458680b10222047c055801512d902e65ad81431752342a034cb1104760f7c65e80b5118a236405c8b1101622c3408880270c2a023c13b84ed043a0bc411d80c3037e06dc23a84e5018e13b40478615161a01a412385cd0605031e0638be906b20dac73f8db481872c44586823b00e902e6588823b161a233c018823b07bd02d6588823b00622c32038cca100e102c658881f0815f0f2412440a983663ca402040a784d20142051cd6b10fe0eba038c0710791028671a877d0a1e149c7438089171d024671a8b9d01223a1c338805081232c4c0148089162a3544107407d962601540138b151c962aec65080719afe0e7c03840779ad629f4302816880e338d46b58d590bde0a6202dc0271ad6012a02ac0db1622028c014404193a2086a000c001161602243338b1080032c2c0f88b1506be14ac00080a312a22c4452983bf119e1e143bd8d8302ea09d438f86a513821f444fa87470012299c147808715a900a60488029162623145288b1700aa010458a8b0b0ef60b3c6ff8adb0d7d0106585804100aa034c587802500522c4c4498a51118a26fc53a833306860ffc3bd85430daa077202ac0291626294401289bf112601542a18b0a80ab2c340148b13118a294458b80550b761dec5854055804a01040148b13118a29441ff87bb0116015447c85df161501560148b1301162314020802514a20ffc3dd834100aa0c446e78211012101562868a5107fe01dc0128a450e9a23e41bf8b1500b23422020c0291626231452883ff0e421c7c37f88c3161500a65868b1719a200a4390871f0dfe1e845854029961601dc02a8dcb008235fc11288cf014e02440138d6b004a1dec0fe8c0d1e5229a478a8029162e0244053877b181a2b6c3d089ff004e068c02a807709c210fc0bf86550c961334261805a80533b141df80e119663a6c4ec8915184a244c64081b1047a29f46d584e9094236e434e8ca110be1a2463e881716be00a202dcb170c4e2c3405e805b06ea0c0c0bd854701be03bc04780a080b72c5c29f813f0da2060418186b502be0db418a851880ab2c2c048805b09c2036c053877b09d2068c02a405b81223c54794801d0036051c19b80411afe089469988cf014e009c6b580251d8a17f41df80e119663a6c4ec8bff190200e453e8b0b0ef607f46068915184a244c02d804303e1016e6d584e900b61a746dc8ca1056a1a24394833f18fa205c2fb80298ee600a471b807d0ede01c2020c09100822c2a053cb0d11ce2c5a048c091004901de01280770123079469a407780ee2c5a046c0450d72330203bc077012200945898b0b0ef6))) (q (q (ReplayFast.packedGroup 6 0x412b402b800200aa03bc00101c501ce000812e80e30004101406f800203b2003c001000d01a6000860880cf000420940618002021202dc00105290156000820c80a30004125404d80021992025c001038d010600081a6807f00040d2403d8002315a01dc001101d00e60008b6e805b00040b240238002086200fc0010239007600086c28037000408a40198002041200bc0010311005600080fa802700042cc400d800203c2005c00103c5002600080d4800b00040394003913e0006000800d0052009c6b581611afe0b7453e400180062c5c00280010a1a276c58a801f0032189c04c869e8003001400f80191616004c5898a5f0002023c0068029162e146c30a8009018a10b43138a770a7214cc04c81e106be1e4c3898251162a02342f14009800a004c589808f162e007c00c80550c2a10b4313853901321e4c3898646800b002c0028af500262c5c585800d00522c3458f86670012006c09c817b1b9634740118d7f002a3284589800d00522c342d6861510ba00e40fc40159e523c5402a8ec5001a005c0138d6b044a34cc1a88aa1047a187c6d58d01161a004c58582591c6a261433f8091131a26540008e8703d600a43b3883b0ee602841ec8c6504920f2465984a4801300340148b0d0cce2c2c00a8b791a3a32cc78a80551d8a003400b80271ad608946998ca105ba08f430f8029161a199c6d58d0100262c2c12c8e35130a19fc048898d00023a1c0f58b17000a0c0c026801d1afe042c58f800b15ea2c4c7948003002a1a6c05083d918ca345c07c84a5079209240208729186a2bac01688c5078a25dc26a89bb0e9e33940048e4c804700340118028807301544e38003002a0034014846f12ee2c542f08690803b00340148b0d0b5a00e2005c00515ea004c71a8055001a00a45868b170b5a3ca4585801700023a1c78a82591a66009c76280c50e3600746508cb318ce36ac58f85b7001634044c2867f012207ac4c6803b1e2a0154762800d0e3632846598b0d163e34cc63385b7001609640098e35018a00746d589850cfe2c2c00b8d01012226340008e8703d6001457a8f29162e00a40138d6b003604e46e58d1d132a1a6c05083d918ca09241e484a5004635fa01dc3030216013468e869b01420f64632803b007235fa01dcf151a2e03e4586804d1966328402a800d005216b40018027000218547438d331ad63b1425283c90492010479e8f3f15d61cbc2ab83c509aa1d3c72581f906fa142432486530b0200fc0bb83fc80731794011c5f50a99004e0068029162e00040098b0d124229fa00bcb0b002e008c58b402d802a098c0064023801a00a428d8015000a0afc09a808f1c02365430a8b0d085a0784120823f04a231bc1a6852f1626224449388bb029a1acc2778d2e804315bc236835f09de150a00bca531615000e00680290c2a000c0fc8b16800702f4000802109da2c4c2778615001a00a45868b9f002e000c299849f04e60d7c5858a5f162e189c0f08c6f1cf209443aa85e3008a1202001cb0b002e02f401084ed1626023c2168615001a00a45868a5f162e189c63788bb00060164284887710fa0df434b845303ea24bc0e08e5d008a1aca001c001004213b402a800d00522c343338dab000a2bd45898a5f002e009c05e8b1718de00545cf81611afe35ac6998cb3190229f40118f151d8a1a2474d8e8704b238d44c28bff007236e433f8dbb131a1ff42d68e4b096e118c6328aef1b4a2de42c186231e5212ac63380a904da2b9c181845f01f208ac00181b4804734cc6598c81002a009c6b58d01084e14bc6334017801a00a400b800f14fe2c5a010c001001a00a458680210026248453f8b16804334cc0008055001a00a401381611afe35ac002802d08a200e40108dab1b723a1c7628e35007607ac2318c6516162c5c5898a5f00aa009c05e8f151d8a00043448e9b1d0e35ac1128d33005a0b740108dab0d3a003401481611afe001422880391b7238d433f8dbb131a008c0478615085a11b424c8bf506be0a4c57a8b0d0a3607e40f086490ca608fc6378c670bc6109c02287eb05f61c8c137803c80770034014802702c235fc6b58d33005a00846d58015009500b658b802d1626008c000808f17ea0d7c0068029161a146c0f08241047e31bc45d8a6f161500b6585801516f200040478615085a11b45fa8293001a00a4586823b0cbe0874141802d0182025423f88de804700040068029161a00ec11f8023138e2c4c0098e1a804700040068029007608fc58680230026386a011c055001a00a478a8ec500021a2474d8e87007608ec6d5802702c235fc1128023190a2a146dc8259097635ac16e8a7d1a02255c6dd898d0c2a10b4149801b1b96001457a8e3503d6118c632826f007b36ac02a800d005234cc58680271d8a2c2c68e80610d3600ce0508622804700ec11d8dab0046001402a802700021854216829315ea003401481611afe023c00a8e871e2a09646998b0d1ad63b1418181470066011401e8b0b1a3a2c4c71a8a5f06a222ec4e389850d6600e465089271b72016c3b38e010cfe02440f5883b131a118c3b98c650142188c054845f1966028a019c005000200ec11a800d011e0144008803b047e000430a842d0526023c002800d005200cc586405197162c4c4e385010fd601e406c40339c360dbc019403b801a) (ReplayFast.packedGroup 6 0x236446788c5162a000c58980011622009c0478adb045a0bc40048005004a00f400480011622186c65e8475001e000c58984ed004a11945d480270c360bc411686eb14b61f840c784011526016c586400584fe03744b08cbd000a11d4585800f1a5a067c5ca400f800606340048adb00022c4411682f11616116469682db09922c34067866b062e16f402682e08017000c0008b1105e2009c11686eb011e001c46c8571119e23142b9855f162a2c4c17085af09da13ac18685a916ce0d7c0028b0b05022e6430b8040800f233c0018b1511b200045888027045a0bc4462808f000e0a9c06e80b70dce0a1430b80df0016000c5888027045a0bc40478285069219e403d86eb162613b458a800f061a0c6c5b38011006e0bfc1bb8359088d004658984ed07c20f942c9835f00fe282a007c003162208b417881c305421b8c01c89ff0249002e03781791619001e001800111b223140038743162a2c4c2718001162200940048cbd0016001400785cd1619003e0018b1509c613b4013808f045a0bc429c830306e21c3c1ae839507f6064461582ab089e186c239400b800608b41788b1309da009c0478cbd00120094140828508ca0d245d4872b112e0c0a003c00300022c4404b8b14800b000c2768a5b095d000e001803b161d000e0098005004a000c000823516da01d4586400380062c3c0038066800b00940008bb11619000e58680030026003401281bd000201d411a8b0f000e090a001c00d00062c2c5898a5f002600940de8027011e10c4178800b0862003400980c1000a00940de8001063a1f5c49582f10b2e194432d802f004e023c24c8539042e01ac44280110ea60adc0d0400b8042007458b800b0b5a05ec02e87528017004c017800d0a7200940de800100ea08dc11a80c1000a0c743eb87571616000c5898a5f011e00542188b0f000e06ac58b800b18de24ac3c9856f11760e140074011837a15c460a400f804a16b458981bd011e000417880c1063a165c280865b0ca2011c0838491008a106c2b74003801a000c009800d004a06f4000800515b201d2002c013000200340128005037a01d2002cb0b161e00a41858259044a34cc0038015001a004c01380190036002c03880cb1e2a005c34480251d0e3a6c0008dad1d8a10c46b582f100da35fc0898b131c6a297c4c2801104a636545428db90cfe36ec4c6800f162a12dc0028f1500523b1400b8e9b001a3a1c34480011b5a2c2c587801d04b238d44c282251afe2a146dc867f1b7626345898d33002a008c00c801b0026009c6b5806d162a12dc2288927125a118c5508c6514fa3404040862304da0434794830915ce0c94030802f1b95001645d845108c632b45508c65140e29f479f8d010102188c1368004802300a40008dad161e096471a898516260894699800d0026009c78a80170d123a1c74d8ec51ad601b46bf804f0056392c3fe845113062a846dd8bbf14fa26346dc84b708c631947948d170022249c49687611a0202043118ae700c200bc6c240119e2a00a4762800d002e3a1c009804f000236b45858b0f061608940368d33162600ac2288aa1177e36e425b846318ca3ca468b8e9b0d12096471a89850ffa392c4c18dbb131a35fc0138d6b14fa22ec52f8007002a006400d800b00e2032c047843105e232b43598891140e1adc79f8761003e0182007c02502262c4c0658011001e06f404785b30766015c0ab8c63016605ac022853902e21e4c2b7836706be0d842f18158803f340400f8ae6805300a403c802480530324586401f8102188a009c0011621002e011816c800b18f40304003804a31ec58b4001961a00044738b1680032c5c0028b1500a2004c003806708621424682807700520df402c83f9082e206446c85ad1616000c00082430b0a15ec062802d133a0c8400f814d18de061c1af809f040a15140258034800b347401485ad163e2c2c009800700ce005400c8a2900e610c40018b1314be009c04780c91a6601546508043018a1c84016899d1966008c02f8321003e1d1c024816d1e52061c01f8a6714d2001417881bd063a1d5c05d883107161d4c384805300ba0234056400580062c4c3fe80511d3601cc3448e35004e35ac1a8834f049a00a40648769047a25545858d330ece32841c381d70cfe2e7429b8e8703d6118c7628c6509b6001400588bb0026001c0338015003228a46d580870b9e05341af8891140e3c540258f3f1a2e21fc030869b00662b9a024cd1d009204c202acb1314be1c6c4e386b9010610cc2e388ef0125000e5858003161e01440148073162e31ec794868909da009c0478e9b1d0e004c003806700aa005478a8d7f1ad6010c031871b0e4200b44538ec5194232cc0118321057e34746838387163e248403e8d33044a096417f8a8503ae034424f85390eae12ec4ab806915ea01dc6d5898d0de23104091809d08c6117c1e4834500c901a66dd85c501123a1a001c0030026239c58b40038052010c4908b1700d2000c63d86f480d300a4218802d04620c845c6400380860c8c014810f018a000c033805b09da062a001cb1700aa00a42d681850c6a13b4001405589da01a2001c82117ce27fc02a80030c2e023c233816702aa236a034c431001a053a032c1b300d10006000806480870004021407d8002033202fc00100bd013e000804e80f3)) (q (ReplayFast.packedGroup 1 0xc0008b11161a00141168009006100160008005001a009400a88cf118a31e458a8b1306422c340018b1100f60bc45a58b5b0af20492002c00b000e) (ReplayFast.packedGroup 0 0x180010e86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008600800000000004000400000000000001000a0000000201000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008600800000000004000400000000000001000a0000000201000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008600800000000004000400000000000001000a0000000201000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 85, 87, 100, 158, 174, 219, 229, 230, 235, 250] 0x40008600800000000004000400000000000001000a0000000201000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
