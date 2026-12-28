import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a472869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x87)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234467851)) (.fork (leaf 0x15224444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x107607262))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xba16c2a853)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762cc5589b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea35462895)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc59893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1622bc568ab)) (.fork (leaf 0x1aa334628c3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346588d)) (.fork (leaf 0xf21d439855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239462865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de33c5788f)) (.fork (leaf 0x2023045e8a1) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1622bc1882f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625c49883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722dc53837) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ae33c648c7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x73066)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1be2844f81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec5789f) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc5588f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62ec5583b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16228448889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c53867)) (.fork (leaf 0x15629c51883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1aa33462845) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc5582b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b22e44c889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x19222424809)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e2444788b) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844f89d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c631461883) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0x20220438841) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x20230440841)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2744a893) (leaf 0x129822))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1131a5) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xb0d5a2b2)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 2 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xea1cc32863)) (.fork (leaf 0x1822fc5789f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1762744d81b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce19431823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2cc51833) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844e821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23346288d)) (.fork (leaf 0xea1cc32855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1762b4558a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644a889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x18620c21803)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c4f897)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3783f) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2bc558a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13a2644a893) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2cc53837) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3345686d)) (.fork (leaf 0x1722c454889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6985b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45b839) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc54831) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a472865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2dc5789f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6388f)) (.fork (leaf 0x104177) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62ec4d893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b897)) (.fork (leaf 0x12e25449883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d44a835) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1be35c678c7)) (.fork (leaf 0x10f1c5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d432835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2c45688d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10815f) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235462855)) (.fork (leaf 0x15e27c4788b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1822844f891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c634c61883) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344678c9)) (.fork (leaf 0x14624c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2744a81d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d45689d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44c895) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xb2d5e2ba)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5b036)) (.fork (leaf 0x1722dc5a899) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x20238440861)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39837) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762cc5583b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x14224447889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762dc59833) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844e891) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ca354628c3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfa1d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b22644b889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba3544e895)) (.fork (leaf 0x2023045c8a1) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45782f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1a62cc49883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ce35c648c7) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3945686d)) (.fork (leaf 0x1722a452889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be27c4d897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5783f) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17627c4d81b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe619431823) (leaf 0x15a29416825)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629c51883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca35462845) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xf21d42a835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2744d893) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19e27c4888f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844f899) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1a632c61883) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x14622c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2544681d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023e460881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xb1d5c2b6)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1622a453889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x6b056)) (.fork (leaf 0x1822e45b899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x13623445883) (leaf 0x124818))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc33837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc718d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b627c4d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1422741081d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224446889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ce38c63867)) (.fork (leaf 0x14e29451883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca354648c5) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ea1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762bc558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2744680d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ca31452865)) (.fork (leaf 0x14227c4e891) (leaf 0x134838))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14227c4e89b)) (.fork (leaf 0x19631461883) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043f871) (leaf 0x122814))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1722d41c835)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1aa2644a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f478881)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2b452825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da334658c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22e454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x111197) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e22c457891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b859) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422744d895) (leaf 0x130830))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625449883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ea2d452835) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1ae324638c3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1942a835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2c45682d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d81b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b23544a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62d459893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1de39c578a7)) (.fork (leaf 0x19a324628c3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x18628c41803) (leaf 0x123816))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xde1ac2784b)) (.fork (leaf 0x1fa2f45689d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x85)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11a804)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437869) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x104159) (leaf 0x4f01e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c48851)) (.fork (leaf 0x19224444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822fc5d8af) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x1762744d88b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0x12223c46889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c71867)) (.fork (leaf 0x1822844e891) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca334628c3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346584d)) (.fork (leaf 0xf21d439835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1722644b889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae34c61853)) (.fork (leaf 0x15a2744888d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10d613424))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x17a2d44e895)) (.fork (leaf 0x2023045c8b1) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104a07) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x720dc1a833)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a626c49883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2dc59897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce33c648c7) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3946686d)) (.fork (leaf 0x1622a452889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7506a)) (.fork (leaf 0x1722dc54839) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635469893)) (.fork (leaf 0x15626c45883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1141f5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x2023f44087d)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c678cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1a228448889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10f1b3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee39c63867)) (.fork (leaf 0x16629c51883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca33462845) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374668c5)) (.fork (leaf 0xf21d432835) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622b45588d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3646a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d459893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14227c4e821) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1c631c61883) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x131832))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xda19426845)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e470881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xb155b2b4)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15229c52889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x6a054)) (.fork (leaf 0x1822e45b8a9) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x11e23445883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1dc39837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x17627c4d893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224446889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844e821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ca334648c5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da374688cd)) (.fork (leaf 0xea1cc32835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762b45588b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12222408809)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea39462865)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x18e31461883) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1422744a81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16a2644a893) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1378be))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1d239c728e3)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22c454889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63746d85b)) (.fork (leaf 0x110197) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a8a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c457891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3345688d)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021e43b869) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0x13625449883) (leaf 0x128820))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d44a835) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1de39c678c7)) (.fork (leaf 0x19e324638c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1d42a835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea1541a815)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2cc51833) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c22844f891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c64851)) (.fork (leaf 0x18624c41803) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xb355f2bc)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x16e2bc53827) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x5d03a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x19226444809) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd219c32863)) (.fork (leaf 0x1822fc5b8af) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xf21dc33837) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16224447889) (leaf 0x12789e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc598a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de39c71867)) (.fork (leaf 0x14227448821) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1d439835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14620c11803)) (.fork (leaf 0x17e2f45d89b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da39452865)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3545a895)) (.fork (leaf 0x202304588a1) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2744d81d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea19431845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822f45d89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3746d85b)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133836))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1de33c6588f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea1941a825)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x110a1f)) (.fork (leaf 0x1722d452835) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c62ac51883) (leaf 0x115623444))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3883906a0c818a30842044) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 98 [97, 100, 106, 114, 66, 34] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1d432855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d88b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235462895)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762d459833) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844f899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1da394568a5)) (.fork (leaf 0x1c632c61883) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c66851)) (.fork (leaf 0x18622c41803) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846c8a1)) (.fork (leaf 0x17a2744a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xba16c2684b)) (.fork (leaf 0x1822f45689d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x138840))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xb255d2b8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61cc31833) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12b826))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x72064)) (.fork (leaf 0x1822e45b839) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623c45883) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da39471865)) (.fork (leaf 0x17e2844f81f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x2023c440871)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17627c4d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c1081f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec59893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c629451883) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ca354668c5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762bc5588b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15222414809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844f89d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1a631461883) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x20220438861) (leaf 0x122894))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121df)) (.fork (leaf 0x1422744681d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2744a893) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f460881)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1ee3cc738e3)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13225c4a889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc48831) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d2394628a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1622b41882d)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c69897)) (.fork (leaf 0x13625c49883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba15422815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ce324638c3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c718c7)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1aa324628c3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x13224444809) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44e83d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10416f) (leaf 0xb4561234)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46441c42c7952e2a8459042bf8fce218215ac38116ea0e0a156c11902cd0aae58688ed17ce239a094c12902cd0a9e4318bdf10c10a965db8b090bc2058c40587c310750a8e588826903c10a7e45586cb0a82139a14dc6c3154e1bca14cc8a902c50a5e3618b148217042c2f68b0e852b14545864217849e085a149c6c305110a461a5835103c22c52147c16704ce1f84434428d961e0df41c28033075e0592145c4a70d1e1932087c8e5021e23aa144caa90de50a1e0b886b90bbe1762142c223030e084a141c6010cf90a065648a75142e2b7a13fc009159e287c54f8ae684fb2c545378a9504d509e638d826684e31dd43bd8b2084db21945ed886884d72c545328be914c109a64c3898902c5099e43a886f02cd03d607a8163131626244bf8b15161e10a420a42659612129c43a883e84c70d5c130c44d0825097616582cd02bd034630089890bb1033e06780d102c909665528b0c84a32aa4586424d85860afc0af424b85920b1c0af42459faa3f920e8c1d11c21090e0e88e0e84830744706423d83a2382a11dc1d11c11069e0d38d288473069c6934237834e349211ac1a71a4508ce0d38d20837706ec68d422f83763462113c1bb1a2d082e0dd8d14841306ec68941bf837e33f2102c1bf19f508060df8cf883ff06fc67b41fb837e33d20fbc00b19d907ce0e78c9683e3073c64a41ef839e324a0f5c1cf192107a60e08c74838f071c63241e7838e318a0e4c1c918ad074e0e48c54837b311c0e981bd187107960e98c3483c72bf42f741e196222a943f689d683bf1a1c5d0868483bb17ec34241db8d16179432541d98b7216ec59041d7961e1f2c4f489b4818f031c58141d19c0a000470341cb84aa181437a41c5809601020e1cc6d18de015e02b8b0a837f33c40b88cf28377343c6888606835b33fc5aa8d00835334ac3138d2c834f34740c08d1e816b337466d8b4d196101c666280b5198d002e0058cd7198a331c05c800b039a073c66b8071190e325c654800b039e070466b807119b232f465f8cb1194a32540eb8c848173326c5a58c9c80e3331c6628c7d167e31fa005c1d900e2073c64c81cd1916072c63d81c718d602e40d481ad037606fc0d3800b1fc63f845fd400b801630220d3c1a7182d06fe0e18c20837706fc61741ad837630fa0d4c1a9189d02e60e28c5c80e3073c0e681c1038e07246568caf1936327464b8c87191231f463f8c7718ca315c05c81bd035a30dc61c8c33184e01c461240b9988e310462180b903a107660e781cd038233046618cb103aa32a464b8c8903af31d46368b3918dd07566588c9b168e32720e9c1d3184605ac61241d3835a309a0e8c5931605073e6468173191d07360e081cb18f107060e681cf038206f40d68c491896310c61b8c391866309c0378c24839f072462c41cd838e319a0e5c1cb0392071462d41cb838e31a20e4cc510006314a0e3cc5f02da31820e2c1a9038231320d4c1bb035230f20ddc1bf037630b20dfc1c3037e307a0e1c1c3038a3f847ef8bf8838b002c60341c3834e30520e0c1a9037a30ea0d4c1bb035230aa0ddc1bf037630720dfc1bf03823f7c7ee8bf68383002c60241bf834e304a0dec1a9035a30a20d4c1bb0352306a0ddc1bb037a3f747ed8bf4837b002c60141bb834e30420d6c1a9183206b40dd8fd91fae2fc20ddc00b17fd06b60d38c0c835306a40d68fdb1fb22fca0d6c00b180106a660781a795fe302a005cafb17f900260048b95001506960048b930015068e0048b91001506860048b8f001506760048b850015001e0048b71001500160028b31000d06060028b2f000d05ce0028b2d000d000e0028b2b000d00060008b29000505c60008b27000505b60008b25000505ae0008b230005059e5808afd1639059657f8afb1635058e57e8b011631057e57d8aff162d05760058aef0011056e0058aeb0011055e56e800a82a72b1400541519586002a099cac1001504c655e800a825f28bc005412d9456002a095c975001504a64038006824f201400341259006001a091c801000d04663ff8006822f1ff400341158ff6001a087c7f9000d04363fb800682071fd400340f58f72000a079c7b3000503c63d8800281df1e9400540ed8c3a001a075c61b000d03a630c800681cf185c00340df8c2a001a06ec613000d0366308800681af183c00340d58c1a001a069c60b000d032e2ea8002818b173c00140bb8a62001a05bc52f000d02be2968006815b14ac00340ab8a52001a054c527000d029e2928006814b148c00340a38a42001a047c51f000d022626a800680fb134400340798992001a03bc4c7000d01d6262800680e7130c0034071891a000a037c48b000501b60038489000901ae0038487000901a600384850009019e003848300090186003848100090176003847f0009016e001847d00010156001847b0001013e00184790001010e0018477000100fe0018475000100f60018473000100ee22e800880730cfc0044037852e001201ac261001100ce0968004806304ac002402b80e20012014c06d0009009e0358004804b01a4002402380ce0012010c0250001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2e65878a110862119a016c02d095e2c22041c2010106339405a8cdb19ba339c2d98b03198e332c65a81c91936026c64e408389e207bc6638cc5017207bc66284f10106072465b8c9f03d613140e181e703a613540f28c31166630ca05cccb1196a02e40e440839936020c64e451382f213fe124821889fb3b1c2288ec8812f025c049815e89f735743498d5e89f30d3c0af40c981922c0a24bc16b101e12f424b41dd8d16077227bc3d31625135626a8c4483df07bc667433f867e3ea2279c33f1f4d13c60f78cd08387070c63844c5898a3202276c83d161113ae04e8185093506de0d98b57036d126e0b682c3093513966d687091b5d138e58983dd04c20d0c1e944e19b5a1c3c6d744df9422210a26ec79109661a1a0bbc69f02ee059c002816489b737ac0e68de889b336ec6d68daf16dd0fd673a88771ced098651283f5162107c61f981f084ab026410c41f794ea29bc59041f196f20f4a0f4c261162907560a082210429073e2888288839b09543ce8b02838308a410741bf833606640af41bb8a2216720d6c6050cf9069e0a0820e81670be4585407182d6125a005c1ad09b2069c0dd81c71a1a06fc0f881e9001607040e681cf19da336c6778c9b03aa01c464e8cdd0aba31ba038cc75191201c464e8c9b19ba336c63e8c7f016616345814071992e321464a8cab197a01c466941e983d232940fb80b5197107c60fb80b503e232f466a800b19dd13660d48d36835b35246a384d9035a34e226cc1c71a1208bc11c8205835234d20e3c20509b207bc66a81c703e232fa26ccceb03de333c6628cc719d233745a78cda83df071c65d8cb903aa07260de8ca0838f06f40f48ca6837b07bc26c84db038e072426a81bc89b7070c63944d9898a320a26acc410982310a269cdf7000e37e2268ce31000a38ca267c4cf054238fa267cb09102238fa1d2c3a516063c0419a8f02874b3c041d28f02899b13345878f79142a3dea266cf7907be3dea19fc33f1f4a10c47d1433f961e0cfa265cfc5034a3f1a0f9cfcd00123f3a0f8c1e9195607cc26281cd190d07a60f884cb038607a2265c4c5190913265868e230fde3892263c6050f161bea262cc7d052a31fa261ccdb19ba171c2e08166853718143c5829a893701340204499961212a449e832c892b05cc0b24493961224f458484a9102620ea248c4a30c99123e382870304cd123627a86de891714dc24e849689132c0c24084878a6a14dc0b142bb857621dc58444858d0203540448166857b0adc38e82d481ab19f406a8680856f1c7c3918266804f0af415b8164804705b401180450081008e01180270361120e2188b0e882f105c58a443194f610c458a448196061684236847f8b5a059a23ec17b02fa057a23dc7ed11dd11e60c7814d0492083223bc17d008111d60408b0288e72c3c1ee834d06f90d1e587834706fe0ebe1d783b102c911c61b2836302bd0f5e1eb83e1163d11be1d28b0288db2c0c2d080a30b3911a6214834b0839119e4d88b0e82532c34477812911c9118e7ac89ed1eb511860d88b3703690f7e1ef8b12820b041415a445f96262df41e9445d92a2256c590445b8b92172c59044598d4e1a94590429991560a6222bc81302c50cfe19f8b0a88ab2c2413381670f7a2102228c90b120a059a227c43d05cd111e38a8b20887327bc4fa8b2086df0dbc5844433954a029c477442d84ce20fa213c2dd14b910964748b0c8847099c41e44119ac635e20f6cdad03da36ba207cb110c061012206cb9f0b4d102e3f68a23054d0e7e1a2839e881316ac133440791de2eac47642cb815a0b2c2bf40af89d20a7a055c0af015615fa202cb11154e09a4201c9db17b6277a066cb03049e0332200c0d307161bea1ffc62907fb17842ec41a19f1a06847c743fb95a22b9a1fccb69041d04a6053812887ef0d2c20d43e99eb23d6c4fd89fd02cd0dde58687ed154a0dda1f1cb0304ae03321e3c0cd16050b6e3b782da878b2a6455182d4878729845e88a6687773a64756419d9e1e067478843b59f5e0ed21dccb8308310ede1a58414864b0c947dc43b5864a3eda176c2ed16150ea64f389e516410e964b38b0c874318843008286873f10a420d439b93ba2c42093cb090246049c41c439584222d9410642ad9612040c086883884f709ec3e98b0e81bb191c06e8644815b02b4156438b81d2037c32142ad855a059a19ccaa506710e1e4b584bf06110e0629a84e681cf03ac073864286ef0b7447242ad96120ab4092883886e71ac42ec4371885e105a187cab1061d0bb61758b7505d90ab605682ac86df059c133880b0f7a20fa1b6c6230f060d9e346868486bf1a343488b2086833d641d98f5a867f3e8c21f8fa4867721ac5d0886886731fb4472432d961220ec5ef8838864f241c59043259f66068c7da43238c0a275a184c3091605034e06980d50c850c8636786cd02c50c6e1348a5c86272a9c187c6050de50b7645282dc861b2c244398a0d10790c2e586889b05122aa408786f901ae059a184c59d175a167a182cb030f2214e42ce43038176059a180c6cb0d8e058a178c5410b010b8e1d982b485c3064c10642dd9142058a16dc77f05b3061c10742d78cfa2f0433f42d590e221cc59042d3816e059a168cb09059e177c2f2816302ce204c3de883a859f19145e0864285972c2405b826702ce) (ReplayFast.packedGroup 6 0x2efc37c4431886210a428c44f993d227ac0b3434d869a13e21cfc39f16291826585842f0be3013417345d5832e06540af411b8236154a2e9c05305cd17461aa843f88521072218c431087e2c3a2e7c2af0562057a2e6c983130a058a2ddc2d50e16099a140c9830fce16420d2c93b034a1dec14045b99e663d3a2d8cf331e9108f67918ef70479169e7668ee08b4b3a8475e45a39d423ada2d0ce7b1d21134e7288e64899f134c26745019b66372226dcdb31b9d135619b8d9c89a3361c6ce44cd9b0e368a104c2091af1132669e8d5482ef05dc6a743a59a7a353a11dc3a50476175479243a5874a3cd211dc23b047a174c77c423b84161744771420b83ce173c76741e783ce173475c41e783ce16ec75141e783ce16e474941e783ce136c73e41e783ce134473341e78992079c105823b1c3513262648e5283cf13340f385b11bc1133626585a71b95132e20785a51b69103e19b85a31b3d0cde19b85a11b110cde10484d51af508ce00087e910d6209c3dd4209838a08cc6b241c582ee08246a841a982da004412581c482ef07ec0d48d3e810b166c19b404182da02140258191008105d634c817502ed0dce316897f02e218042f1837287032294277816d0d7a14341c043ff809e00fc20740af82da1404057433f82e2261436683fe84bf28a42f8406584be01920dec1bd0c11074e0de8ccb03a6133467141fb837a07ec2658ccc8343068419f45ed834217b22ebc5d70bd919767aa8f688caf3d5c7b346559eaa3d9a328cf2b1e8118ee7958f3e8c733bb412146359d863b6a319cec51db118c67618ed88c3f3a64757461d9ce23a1a30dce731d0d18667398e888c2f08dc72e41d19baa074230acdd703a1184e6d58dbe8c2336a46df460f9b563702306cd811b25002e0058d708c17002c6b74609999607ea0dec609037a328a304cc9f196d07ce7de81f284733eec0f9422f9f7a3f02102cfbb1f81020e0418d5883cb020c6ab400b8106002c6ad41c783ca3502041c609040a08e41178083038e342a304c1e51a8917be0f28d4283e73efc0f943259f620c9219fcfa1067d17b67cf833e89e73e7427945d99f3613ca0d0cf770341175e7ba81a0898b3dc4262435d9eda0d721d2c5d51e41090e77f824284833bf4120419d9df606741d28f08833b067478b45d58ba6175477a83a51e0917560ce8f128ba73b7c2e8cecb0b9f3ad42e6ce9f0b773a3c2dcce7909b7398c268c4c91c9d08de7108236846b387c11a42279c3a089a267ce190415132611d84cf09a2385c2648e2689a3134471a44cf899e39020e8cde703a107fe6f281fe83d7378c0f544d39bbe079a11dc5b10476134c6ee84db1bd9134e2698dfa8b63371c2d3cdb10b4b366c2d1cd850b4335dc26acd6104673534104c1a91a7507ee67081d2835313340d482330412340c66f81fa835306a469744cd9992132e64f8cb2838730cc0e142459862070a0f9c24503e6132c7e541f383e63f4a122c245099a132c7e444cd83e63f420d0c1a11f1613347c041a183423e52262c4c51f1213347bf44c583423e4a1aec35d1f0e13347be435d83423e42121c243074a3c32121c19d1e35090612083a51e1509060ce8f18847b08f41d28f06847b067478a4237846e08f42648e2e847b134471e4237899e392211ac235046e1324716423789a238ea11ac4cf1c8d089e1138235099238aa11ac4d11c71089e2678e448417082c11384c91c51089e2688e368417133c72141d183a2082c26d8df48417134c70141ff848607fc26d8df283ff134c70041eb848207ac26d8df083d7134c6ff41e7847a079c26d8dee83cf134c6fe41e583ca08dc0418d07044d07960d48d3283a7074c11a820b03fe34120e9c1a91a61070e0f584c50386079c0e981e509a90d461ae8b1106a22604587459f9f0609847c2459d930a178c35c85328b372594586447782da017c23b40f782e2051c08d80f688df05b40248040866b166c19a846e8b37245c18a459982e20d2407f80f689231a3c248407b82da01ec02f804087ef2c5421483f68b2f02640c78249029a0862245c16b09150ff60b883fc8b2b05b423b4105961e0ec408243fb82e2051408e80f6801300241fd429186860a421c3c38716050a7e0b6829e839709240e540d182e20342131c2631629164e1078b5d0425043e0878b0c856b0ad458743a193120e8220cc4191629104e2098b148837106c58a439d873a2c42003c0070f510b9e1738b0a8b2300043dd458f93662c3a2c6c9d9162115f64f08b108ae7276c588456783462b1a2b2c9d71621158e4ef8b1088cb0694232456191ce2c322aec8ef161909fe4ad827e80c70a5457f806289af000c26b455b90862c222acc84116110df61be8b0e8aa705c407b42e585ca2c2a174c2e916150bae1758b0a85df0bbc58545498302187a29ac16d00810e161c28b0e86f70dec587437f86fe2c3a1c1c383161d0e9e1d38b1087470e8c58843d387a62c4a299c1710bb114c64da8b0e8a5f26dc587452d93722c3a295c83b161114a641f8b088a4f23ac586452591ca2c32291ca61162914865328b148a3f0024573451d94ba2c5228dca67162914665318b148a2f297c58a40c381862c0a20ac415162914562d18b0289cf05b427344f18b4e2c0a257c59d160511ae2d28b028403167c58141ef8b422c0a0e4c00908d5))) (q (ReplayFast.packedGroup 6 0x20f63c686f2907720ec5874573962215f45de85729077163c5db852c90731b0c5538a68906f04040d748358aa60e341c1482f8006059a416c7eb0b21209e53c8a6890472554205482182020df240fca2303c111ee4aa847a8f9b2c3c0b185cd0f9920760e686fa903725ec5528a6880a301441754025818e0094061447f8b5611fa018c1af006206ca089c4bf03dd03e607c81130aa50ede58a8429076d0c6e58a8aa70635204e21587ae8d27153c31584bb0d2502e658787c30171202621782e68fa31734337463992862534590459f84b60efc2c8435d8fa218e211ec59f0fa208f2122c24506b908ee255859f0fa2070c39a823b1e9d06763e8819c8bdf12ac2f744cf8e6a133a113c735044d132e25581c30996373a11ac7350469185e39a861683cb12ac0f241c78956071a041c4ab0105135625581c309a9103e25581c3081d079e0e187350956079a0bbc1c3095605da403c1c30956132c6e442098956070c10441c58956070c0e241fb8956070c0fd40b58956070c05a43378956070c19b8da28c1b002c30645d7848a175a0d0c245034117b612285ec898b091426246518b3e194231dc59f0c7509063e8824084871f447778242900b167c79344538b3e3ca213dc53f0a86058a12dc27b1615072622983ef0666096c0e44803823e154a400c29d16251ffe0a6814f02bd12065818067096612023fdc49109461a3c3fd47fd8c9a1fee5db86468ff312fc51188608fef2c2c029843d05c91fd658a86c3155214723f9cb0d1552142421245938446164a3f8caa70c0a1bea2d9ccdd0b66336a3efcc9b0a7a32723eec4f912f6100a3ecc97b09f214ba123c149048e08523ebc7790c891f56124807f04251f4e0e184ab038a13ec20847cf92aa24ba3bdc43d0ef51186215818708c11d7637a8bc70de5182e58884030fda0ea450f8564877f202c407816282df27b41df8b10801712ac305875d1a9605bc3e7800a8ebb0794005416f82de34e22cfcb131e3a0d4478f44ab99fe042c68042458b3e2c4a0e1c1c30956091239acb0b0e6a1d7458447d19de60ca477847cf838e020a3dec7bd0fbe164208ac1150ac51f363e184668aa315342a8816282070464081855c821b0494086855c8f93145403a84ae8dc716b425286e31746160a3e3cb0302ce12d424047c5960616ac28285148f831fb44f147bf8292093c1ca47bb94261eda3dcca110bd60b3a3dbc3df161d045e27681170a550ca6585894f06522c2201bc03705fe05923dacb030a220c2208ac1150ac9107e20f841c8b6f16dc2da8b208e4f2c24133872702cd1ece34585f903bd1ec6584826702ce1f2c2ad4767954e1aea242c4850dd62c2a3aac7550ab512165898767090a088c046820f042605342e7824908de0a541c347af889a1072020c05f0081076e34585e503b62e6c326472f87aa2c7a392c2470e5d121658982a90e4a1d9c3d78b130446166c046820f0426053431385cf090a2e842cd846f052a02f418447af811a088c2c947ad8d16059a395c5250e56157405381668f572c3455487a98a2214923d3c17102c51e8e7b18f6506823d0c7a6477b80a61dea242cb0d0f462aa438e84848f4b3d347af41d39b5a1c4c6d741bd886e119205ac1bd016a074a3d1c0d5097e2c0c1248aa90f111e8672a8e6882df35740b78d5e890b121439584b702cd1c76586871c8d0b17ec2b180eb0d091e7e79b8f4c8f3b1c5c0b34797840a08e23abc1ad0c0a1d5a3cacd831b1503a62fc868501d21bf23c4c5f90df603a4342477b821206ba3bacdad0e2e36ba0c8c1090705035e37c80d70de5063e0c7819102bd1dce0c1818502bd1dc64328bd910cd1db625a88648ecf2c4c0c181850b9d1d7e74e8ea48ebb384c13d8e148e3b142429380bb0df10eb61d6871c8eb7157405385248bb7176c2994759955214440e780d70df11d5e03b868487830f0458f47078e021c1a3aacb9b0ab11d2e25f8b028d771c0c35d47478a66058a383c70716411d0e75f8ed48e83143c0b147359c2609dc70a4731849e1cbe0a4820c8e572c343f0855d024a21aa170c24905c11ca613381670fc221aa393c7cb0a511c9636c8b0a8e472ed432347219e763d447b1471f8166059238ec3ab163d1c6e3f0833a8e2b1c140b3471184922c0a387c6210c4a058a385cd8b1b411c2625f840a85a72c3458185110a4e043c16985148de31c1428486f88ddf2c0c4b18b030a2212fc25746ed89de139a375c08d063e0c52374c20d16b6084a044c4a709da022432346e78bf21c0c37d46e581da036437d46e3894a16b42c346e19626050458983dd08bd1b6e58185ab0a0e145236ccb15030e1b5621784148da72c242548a110a5519c6302851115621bca241c76f0d4d1106220848281172c3c27c8670810f021c045815e8da31da434a876084ef09dc58546c982c61a7403846c5832e06542e746bb8bfa1bea35bc7690d4f188c3b043f184c20fc443045bb84ce1c442dd46a5831a062c2e7469f944606b224fc49f00e11a76317862d02c51a6e09e815e8d33287434886808807100c5884697848e0862242c86110ca043424246958c5618a40b14693894201c233ec15f08fa19f2344c0fd0cff04742a9467d81fa04d42a943fd8c520ff2339c16704ce1f8c4354671961e14b429787cb0bd2059a337c7c30b2119b628287050dfa) (q (ReplayFast.packedGroup 6 0x1f1a4d7c1ed1b2d26366dc8d8309a1262e2f188d289b7136c0f5498182020ef24bcc1090779222e4458e6092ef3eac4578fac92eb3a2c58582c51d1913666d384d88b0b1a743c8876083fb16145cc858883f307f40fc8164823703fc08d49739ae606246ba4971962a10a4160841492df2c5416083b68fc71f8c4b547219daa1c8240bc8431ea11a6e40b881902c5050e0a1869a8a031404267496d8a8a2064427496b897a219a037c06f10cd259e12480990dd125961248141045201fc10c47df869610ac0c840f7820203da392c0990e49071604d8b03198a16cc0e241fb83f6026e64d8c9d0fbe026c581495f900a39b24adc3e507092546214834b076e2dac20d472191721c820c8cb0f07ba06424a7c31f01020c520fdc1fb016a16cc66346e196260d2c370494b82da058a4a4c18908291cb63bf872d11a9251e1cd8bdd0ac519c63cc8670928b08840c381a6927f12f449f4941961e0594139828c927f151424f40279cea009c73b459983d636dc6e6411f823e16620cec651033a12ac39a81c304163b9a0f5c65103d5133e32884ce83ff19440ff46158ca218520e8c65103a10dee587843d02120dec5c3837c92772c3c2148345070924e655486af0a3924be29d893d125d24de04c853d0ddd24d62ff859c92672c241f284a9022d24c613684b70ce5249608482210ee601340d7481d961e041c1d883828f2b36ec26c84e50f290fe610883f910390ef621e81ae82df0ef40b7816486a30d445894683896e1a0a074c0e917561e2206ac4bf0f220352441ce75110639da377c6ef0f322c0a1f2c3e50f762c2248ecb110aca2fac2c649198f32181437f49179ebe3d842318f2f0b6119fe7ac8f5b13fa19fa325c64d1736192a48ac4b70d1e1a0231dc63b074900ce01983849227161c2bf85570efe084a35ec03f009e18842f085ff11fd0e76588812107391ae635c86bd02c515262f287030d161522488c1cd0f160a12487c6030a65243658a88a70a39241e2de85c307d119466ed877f1bb1020e3288083120a354a041c0831ad524166ae8d5f16c2352a33fcf590cfe3d6a481c543093d23fe2e6874691e71e6447948fb844202640a0851291f305ec1ad880290f3144443c48f78a221f2247acb0f0b1e2f54297454b8a96153c0b148f381322c0a477c14904310d4e0df83530aa50fe61fc821091db08843b9820e835b12fc0d648eb8f1a14e428a48e98a721d82193c8ff064d239e34585e70c951fbe3f78b0c91cb1fb458648e380a606ba453c8a716192376111808d041d236e58487c30da506b63cc81ac8f6b2c0c4b187b491b302643df48d79b5a07e46d748d5841e2d2410a46139506159a307c6130c1e36b46d78da516de365a469cb0f14f2119a054c58301521602468c223119f061c10c48ab88ce04c429843fb82020fea31dcb03198a1f7c05a445391562c3a121c24308a5089e121863a83d707ac11341e583ca35aa328c0831ad9114e2298650919b114c79e4237833a3b347734235846a1cd411b8e5e919708d472d4805846a39620cec19d10090906775824091630274458453d813614f458148af961a2ada2abc09b0aae2c0a2aac09b0aaa2c0a3eec061115d1f4602a87d08fb3088c3b982128f0b1f7458846978fb22c3a342c6851621174e111808d02921a5a2d7cb0b087a174a240c061090107be29c87850b5e07ba140c8a105011a2609a8688908f0a7458944df89be2c220d4c00d035112e62208a90891712e4245482f8942211a33fc3cb105d13261ad867e87bf17bc264429f8a1e0a7a1d5cb0f07be0eaa464c1cd04921d72463caa50a3523162cd896312aa2c0c04c831491872aa428c48c186b20d6c0af4091812214d245fc4a50ab122f62a388bb8f161b0c2414407880e2c3245ccee9048122be4578b0e916f089410d8b1e87570eac1c248b5895214aa459c1cd041922b62ff88ac9163027c0af40b1811a02c2457c4f90bd2163a456c5e30a651a0e34786828d0f01f403a86868be7073437445db8be6176a455c37f070a042c1ef86449153064c3d748a3844606ca13bc6af04ed0d4e1a9835502bd174621f85d106a6057a44bc09d0a690256048809502bd0d761ae863a8577118c58842b985720aec58f42ff85fe2c2a44aced111272014772819c8b0f16145cb85868f5b1a3c3d648918d821afc0b142ff9d8e0bfc76440db99ba336c06d85b31605223e1a083e916210aee73a82bb1ced0ae673b8e75057222361fa8b08911739d45bf8e768b4f169c11e4457902a115a444cb0312ba12ba443c5090e2e221637c8bbb0ded22062838b0c90bb1ab428786ec81932c0c12480c89023150427786ad10b904fe09d813f02bd0a861508811161106d6254877f0c8900ae0d7802b036921fe6cb84e51b4236da3ebc4a90fad1c8626284530e4121f6160842f083921e63e480d705a521de28786cb0511217e44c889d02c5217644e88538a1e139a38ccdad1b5e138438c8b208e5f0f6439744d99b7a13646cb8da090a308545a1820c909f12f4312849d00e121260e9877502cd211e3128496908b24f4254858289171894245430381ae1be41818424905f0ecc1e48b1102ca27ec417484388a63cea1cecb1107e60e721dec3bd13da2c42086c10d0675210614a85248cff051c33f483f92aa149213bcaa914d1096e13b825b1611) (ReplayFast.packedGroup 6 0x29822fac5f50bba23fa55cc0610bd229ca55ac4a50b5a160a54fc1fb153d2ace3c086fa955f1dcc477426184c22c4a556c229038202340c483f8950b0ac45424aab9d06187a517c5b9145d2a8629e84f0899f140427284ce89ab133c26a8aa095470fd47264aa189ca140254fc3df141d045658886050eae1bcc08a86fa953b39841fa84d295372c44553860506261fc43ab8115814a045218cc319065e0c5254cc1cd11e61ba254bc29d16252a5625e82a292af144429348898d86148a2b1c957155e1e6c28f41158ac6045437281668e9708843b988d4845f1d2c44441f3845e07ca548c52717b21092542c2af150929f61338a7c951f1e2c354887e950b06fc0e0436386ca0d8c5424a8d82fe21f2384c9630e111fe63f689630ff12a2e26d84e4950f12f44814a8591622512540c0810ddd1206030848084833b441204a7f919639b20cbced3048101ee0cb807a94fb12dc433487f8bf21c0c43f474784ce1ca425b877086e70dcc0b146fd8d3a1d1a36acbab0df904f609e86d494f717e437d445b99ba116c66d48f9827a23e251dc141128a2d2451d4263832a098a53bc19704c529ce35487150dbd14ce2ee853294cb088453242bd8c0a045211ccb11154a0af2102c205047129b658886051319299e2fd858c94cb025427f46818d02059a43fc6fd17561b9a20ac87f13b10cf62228b8d06e102165c6841480cb0214032833c94c702d41d24a619cda297e741896494bb3ac42d1437185820dc22d8cf391e9a3d9426281a1040a16c411c41b3885e014c0d94a4b960612fc3cc87b4949304dc51d49bd9e723d347b284c5034208bc0f985b193be09147af8f6106823cb42d8498d96222ac43f6891c899b360c6c584cd131926e67608ed4924b3d7c1da44cf9b06103c28089af099d05d60ba8d5c86a70054008835289e313c45814735802600344924537901e14dc39a46bd830e237230ac05b0d8e1af21fdc34903060fea11ac615046907460e882348c2f185430b432583a2185a117c325045d081619282048c3f26e430f49bb93723aaa4b2c9b91d5107960f289bc8107020c4de41ff9ba607fa4a8cd691375114e09a845281fb05ec07e49478326259249fc9511629205640a893e92670f6c49948eb85522c4a3eec8eb16051f4603487dc8b3f015402d859e8ba7010c3e8435582f2174a15bc355056d1cb60c4872c8fbf251c58846bf8fbe2c3a2edc6210bb51a4e407869283df07bc58143fd8d7e25fc30183fc83c7042c0f147219d7e1c82523c2c1129d1b06360850f0f160c3a521c04900f521ee43d8f5a907b144441e48078856105223bc04d08ed011604980590089133e40384ce93e727cc7ad4793955a1e4a520cdb709b5132e7588eba89032c0c033848083d7132c0f54a3f8a8215140b14a3b8442061c10a4a3782f2259a51ac6010b3921b643a84b710d928c620884cc945f3d8c516cf5f0957131412284aa945713141da4a29956214443cc86050eb913ce2728db6892b33740708cda876b0684122832509e608bc1da81f2826b2c3c1c28b5306fd046e09a811a87933d647ad83e907960f2424a413f827e083a15bc135056d289e4668f509107087410c45d99cea39dc44185d8838302340e04a259cd226fa50ec23f14331dcc10c498d931a07b46db4a139ba207fa0b7cf5902de3d6a507cd67137504ee09d811e81fb03f4401417582ea357a4dfce7f137d281e0ec84f893ff062c0c6815e93f73a9475d49f583622d440d949ed882236324f0c41109a114162fe89fd080513c628284f093bf13cc1da49dd9cfe26fc75249db922e0014424498d9b1a365c43f8da1131927666e681ea93af10446c68da0808b011429a49d5894a13b24d9c78b0f65208634585e70c910ade0ca811a84f30adc13c451380fe088c28946ad961e10ac41045a193662c3a269c4d30b411aae35586ad02c5274e58a82c112a100d61068035041d270e58887e513851e4e3c9851e939f062410649cd9606258c2888514939704042a949c98492026410649c78d8e27162ff8532938727ec2c649c181321cc24bbc68b0bca19324bac09905c1128e34784a30c8d25ce0c486c3041e08823e3c09f0ee512ae0d084f309551f163e287c68d2f2c3c03080690bd21a5a47cc0fd11f124c65818791136113c6035806908fe13c45cf87c4922f36b40fc8dae890311fc24084b3175213c236ac0fd0aa51a0603a807d0d01111658a82c10da9107e222841e90f727cc4fc8b208f2f099c49847358976127a328c9fb02cd176643d816689570c941da8796847b2c447a18f4d122d082e2ec83b4833b058c3f3833a813725d44b9809b0339070e4ba809b12e6194411e8735038612ac1058ee08fa725cc04d87d2847725d44b9809b0ca208ea2d0c9750b41132e04d89730995187e4ba861e877725d41dd44d5813625cc26a440f813625cc20741e792ea25cc04d865103cd05de04d8176900f026c4b988068413026c4b98208816b026c05a441192e6104219bc97301360cda306c9730c19002e4b9800b1b023652192c97706490ed64bb83b4937f25d474a49bd92e635fa4ddc9731af926e64ba8e96881b103428a49b784f6217215ec7ed0af909e615e827905a9106e58a841b16d610522c5c53908fe162a38ac7030e2926d607f855293670424215837c93632c0c29c89630db6)))) (q (q (ReplayFast.packedGroup 6 0x230c30a82dc810b1554008829d16120b0c00985430e921cf40a08357037e2c3414483dd161e10bc3d780850ba60b742ff8b428513004c0df8b0d06ae0a7458482c30552150c3a4873d0e9e1e2421787af010a295c16e89c50bfe1b5414480df0a12237c47088ce8f130d5c58482c30552000c3b687490aaa1cf43a78141156e0f4c1308789161205042e9833c8f132c3c214843f0f5e1cd41c487890de204d4133872904b60cd43aa4b4385120a544d748cf84ce0cea2e9c0110a722c0c2aa88cf135e0a54591827b00b31f9c2e94047808e016429a44ad820a12b2572c7bb15c9021658a81bf01092d061ab887c91a728444694b3f97aa156250cc22114312cf61ee8a3c96570ac41264b298156115256dc32f062e0c5256cc87504d92b4e53e83d304c2159240cc15f069a26d23b6c2210eda14e4581476d8aaa05041278219030a060c2e742e590ea1db2059c27301660b9224ec2a9162501c625e88190a8a189424e80708f6b08340e687b491a7234c5874503954a140c5e5851c95830734127869e91e3142419388f09127224c52e8ed2957306244284aaf897a102a20bc2fb09ea099a042cb15010a105a256cb0f02ca0ebc59542b3895a0acc2ac4a8b920e21ea543c6950c89233e11088ce94fb2c4c1f9835707a5299658783dd0209201e27781fc8ab70a7458442fb96120bec2ad477b84621dea37ac8071629029e05d80a70de9127e407849e8e2302dc05388c68187130425f8711018507960f28d5d0106071c69c8b5f1abd28ae0468aae83d72a2c0f5403f807e28aa50ec17914c9239610d8a1c86630cc42cd88e5054d204e0bf881289e70d5c5944209841213ca53bc03f15b1277e10489de9487018453e4a2180da2ae2386c055158111d64aa84748a5f14bc587415b82b61c324d7c18d135d19be4be866e905b25f441648bf917e2c224a4c6af129103b606c80ec937b14e456d40fb801e03ea0ddc1bb160504761b0811c8c5f18bc543479394ee2c521b8c37116290cf619e8b1484c7098c58a4517855e2c4a209ca210f2508f64de823c86a7003c1a9419586c2065440143b9962a0ee420943c3962a14845f3851685930f0c58a407b859201ea366c62d0d991b5636a86fa81ef0d3c07b48c795a62c0a0bec17d14850cd619483348e3f1c7c7634503918e2c52213c04300b62c54552842689c7288c2718b1089d313a428145dd8bba23d2045cb0f12f629e40454b3b9d3a168a59cc76f16011a1e3438166921b243458a4b378206059a3d4cb0d15621ea259ac18109f92cce3d681de957b2af458a425984b21572598cb1513fe1112239c77f0ede084a1d3cb0f087a2c3c137847287472c441d38b5907452cbe43a84d6965b0c7418b83ac88eb166c4b1847506292cae1398134906320c4133882b01512ca62268a8c8e3f3b2417f871e88d72c0c23f81670a0e11aa593c6b514f214824cec03f145618044ce87c0964b063c27f4b238d8e073412485ff05112c760858b189637177c3eb4b19961e0d0c1d682b485cf2c2c18f804b05cd0bee5cc852880a32c2c21a82fb00a12c5e02c8896955f088c5574b0784de0dfa461c8c316292c163b786230ff52c0631188e695ff2c5456a889b1187230c5f687f495fb1ad450aca790a4501ee025807a91132c5455388888a5f17ac53c852e8f6f28543db4afb8b12160c02b832905cd238e111842f030e238a57cc187085e00c255fc90112122c824bbc77912ed2ade55b8aa9082520b63e1882c8dc724f437141c383863a72366c6cd01a1277e27989d8880f2c344aa8406848b277c11e85b9157e091257bc5cd161d0f1e42083c6857f255415f4af59da6224a413c6b5104d11ee23d8b0c91a717ac46944db8e0e136a579c6b502c617342f186fc9457180437e4473961e0424239423d9e863ce47a6823d1eca28aa578cd8b1b4e1e52536cb11144629b22fac03f0be913ce0fd85ef1aa6283c6c6833709e607aa577c35b06b2021a576c2af16252bae04b847695d3188c0ed464f895228443274ae781de2c82572cb1307e60d5c27b48bf90ea22fa545c40f151521ee43d8f5895c72c3c1a183af03212b3658983fb0b9d2a761a68acc8e1b1c342dd4a3d96260d0c1f983d29467392c54e45038a06139a337c7e90cdd26be006824b009a14d24abcb0d12b2255a486c6c30a390f9e0c28592837b0f9c0de47d5858224322b3c3dd1625067e0d5819f11a9136e0fb8566899b28cc51e84028823088c0bc87d483d707ec2f78d53141e0e9420884cd1b06103c0f589af09b52b863ff851295bf129c3fe4add8d26058a56dc791090500ce019837c95b309a44874ab7956e2c32474c78d0d8623a23e4c3bb0c610b4e3e482d281db03b436a86e4811302245844ad78d1e192207bc17b01ed2b4e2358bb104012b360af847d01ed23a63b788e891872c5436188c28cc3198432341f98936057a088c00303f103ee07d811106a52afe1a08f5e8f4b2c447a283410f49159e2b38b208297052c55f47558eaa2c22563c10b07051a260c58688958b3dac2624ac383ae059a503c6f50dee2f324f3c18d08dd27964f289e7140d06ee3c681ba958309a441648d180fe234208ec147031604744e549f393e63d6255fc14702bd23460a4824f11a12af628c8bef0a2d2aee6db81fe873715f45df839a94c312c443348ff900a) (q (ReplayFast.packedGroup 6 0x2c4c09c8a7c9567056c55982d495d70abc57585ce8bbb27ac2ee4465863a11925a5c26916292d261d0882f02c52d1e55483010a391fe615082a90ff12d1648a8bbb0d052d0e3bf876904250ee64578aa507712d0614e8b12850f17fc143458f86a20d0c2c74b35897e1e642dd4a2b8ee611ba223c4bf088d28761278a2a842f04dc10b49d59a9613ec58c488395e2284a3cac7951b4a144e2898d96827f088409f45d5889a21f20f4c5d503d10fbe11f888287d70fac1f78b1e8567096c159498b93162c3a41fcb350e3d209e50e8ec68d132c343f6883e8c3725ec413436186c21a2230cc6190c36222c736411382262c0a0d6ca2303590e960fd83a48b771444223c9630b51056e439887102b6111c2dd46fb8df62c220e9cb0903a61dd437d47b1855e0ac44ff46fb84ce27543d8452d961e1f2c4f4852c89bf1bec26f4b1b917e21d425286fa9633354c5074b1794da2c32296c52d161d1a9e3c586a695f3012c29a4af7868a22a24b9c141013225ca56ccda51b752afe24a89da8a9317e42a44a259cc20fd451245f7962a064c2fb48e98d2a23a24f2c8af0d75257627c89e28b6b11fc4ae415d82ba16d44f24ab7896a2b6244fc89f1615140e2818b1492bb1dac4ae489f9136227c36c4a9180f221aa543c2a91625299e2888959021d1f7e0b387150a121bfa06bc78d0a22035a2fbcb15089a0ee2299c5f70a6503460b1845701a114c633d86750fbd14b62968bb90a61287655f8ec8933b261c3f4859e92bb13d40fe493f84c20f4a47ec4f502cd233e34a88ad942217ac3eb486d80a6260242fcb0d0132292a401c6c310791f9606e836e8edb18a458d474f84d2140a322c4a90c8910664578aa908311d2608088028d031da43dc40d581aa1a0239ec163077e18ba37dcbd509d90af615e8b108d0b1c3c4e246438bd62a1a2e9c34309ed15765e18642825b218409688688057040400a89ff085600aa0ddcb0312c606ea052c6fb014a1bca256cb130282138a225c10b02120b3a213c2c1087d107e3b988dc878312a43dc439b8fca23f42ae439993fa299a1cbcb1115621fb42c64201960612fc4b187990a22080216fc1bf08390a0e1cd8b10842308b4232418f8bfe1e2c38a86d482e72a4458640e989fa000c38f408592ba20344974059839a1e2c108403f87ca09841e940258a86016458a8b0d0e921cf43a9818f1552009446182dd02e217fc379829509d6173a012c03f1622021458783dd06860e643b6818f161a00fc5888b0f0552292c29c873d0e921d3c0a084e301d20d0c1ee855502e60f045ba827516120a843a382670b361dc415884c1004a080c129823f072e2c3c1ee831d062e0b7c5c08b1901fe0a0a1cbc8c5049a03fc1cb43c1961e0f7401f837b16210e661d7810905690e5e41a84f685072c5c2e7418f8a7223ec5814115919e2c5202cc03f162201640c9844d1681016608a803f16220d5c58687490e9e063c14e82c100b205c44e288ad021608840c3842f035e01342e740599612016436c421d8de2099a0dcc8af15520ee20c7c03f16220d5c5878429010a0f742568173161a1db43a485550e7a1d3c0a0853905522c0c14e82c11612138c15080e90e8e099c2cd88c50ee20abc158831d062e13040df802508d2094c11f8443163e0fac27b4115830e14e4581829d0eda00fc58885430a7e2c241548357161a02143a4873d0e9e04542e68444822b0b0408a835702822c3c1ee842908d2138c25682a101d205cc28b83d30e8e0ac41c48397118a24ec40c82df162d04561ab8193089a07a42348af681a3217c416403f961a1d243a985430a7e288c14e8b09022a08745528269007e150c29f8b0d02821d4c3a4829d1612045415782b1043a09a455287d506ae06fc0c782af056206fc2a1853f0eda2c340a087490a722c0c14e8b09022a08741348aa514461cf43a7805902e2180406882830b9e1f0408584b709f20884026842f143a221c0dc418f961e0f74234839909ed00fe21383c302c600fc300899d0216063c3e0421d962a0d5c16086d8831f2c3c1ee834305c5045658687ed0eda288c29f85430e7a1d3c15082af056204542cd886d0ba6156c5878a6c822b151c15882af161a1fb43b68a230a722c0c29f85430e92155439e874f0ea605043428aa504d20a8c3ea81150ae6180418a818f09fe09ec02c82dd063a0c5c10e8427161e10c42cf834b08d204d420f844b07811a1615882af161a156c5878a6c8ba71fb45118aa504d20a8c34285730c022d0a290c05315f10216158808485130e241e94085810a0a2429081410eda138c1a683dd0a722c0c29f85430e921cf43a7851707a6173c07f855b11f610f43b98835156e2c422adcb1505820eda290c55b069a145c2e78171166201645864289961a2c3c0428289053a2c2430a805885132c5423882c10db1016629f854300b102163b6893f054214fc2a187490ea6021458a8b0d15520a2422085210b9a10f45874289961a0a8404285470aaa14e458185430ea60a2458783430586004c0a088e50ee6064424d8a19017a094c2e94059877e09ec16e805896870b74094493f962214fc2a187490e7a1d3c302893f161e29b4586493f9622288c1618013127e0edc55bc26915350ede58a81bf076d24fe49f82a31619233e2e68a7907851e2637887288ba72cb418a4289962a) (ReplayFast.packedGroup 6 0x51e5538b03026a000404b81470baa2c3c1a589870fd2040408e818b0aa6181c5118564899f24f426745d585420a745848281161904d609a8b030ff22c3209ac965030e1804302898714461fa455389e30246096c47b835700021f0c5858b0f08520ecc49d813506fe0f940858101126a0d5c2ea4935879a02544b581cd126a181455386230d8602945b4496b872a086431181b492cb0a745844951839a084a485c90b161924d646a877f09520b3a300cb0d0542180247bc7e9130e288c191caa706450b7e21482de911b1e3447b446d944625aa140c7c30501044e58184bf08da044a013c02711191fd658a88a10fe91f4e52f87d31117222c734458780ae161a48cc14104420862487c12302cd241627d89ec8c8b2844322462d8c5a24d23e3c5cf162519462e78b128b1b08543e3839487332c442c683990ca107ee0fd8a0f12a224141d2490b92aa1caa469c8af089a15f2465c50109f6278245ec77d0eee2c8222eca310b321e0c0f6882c84630c7c2d74217838e11742f78d39198a32c411882168b672c0c66285b302ed140e16e850280df2c24133806f117912e650884b8917b2c241338a610e4d22760e68b68824b046409285289107092c0bfc44d02fe1532425cb1305620abc4bd835116622c2a41dc779078112e625084b88d132c3444e8688907325545b0482d9b2e278240fc78b0de5206e58484a9127a13b2409cda11575186e457844d0c35203e4d389ad065902d605a8a0f12a22414531480588ba27523f2cd3909f62a7a0e8c60d03a11f4e74289648fa33a144dd461f9d0a187a3e7ce8313751e3e4658e6e8c33201430c41ff9b7207fa3c1cdb913b107960f28d8e8ecb07946c8400b83ca002a041c0831b1d1d860418d908e9f020c00544d18fa613421efc7d31b1907ee0fd83de8bdf07ec2f740b5816a0f7a20bc41716111d265a38b1483d307a458a47178e9e2c52358c6ab16ad082641d88f4816702cc585418f8d62063a0f5c20903d517d636385f48e1b2b5445e46dd8c461e0c3b287608067262401943db87b62d8a356c7d116250a1e31082868bbb25fc2ee45d38ba62c4a26fc4df161114162828b108d072c9c58a466f94ce2c320bdc17b0e910e6e1cd8b0c8c87234c587439987322c42317c81f1621186e57e8b148c130d14409415780ba290a049c09302ad10362068b028c03010c386402b801e00aa0a2c80b0cdd03ee0a280fa8acf203c317446d88da0352299c7ed0e55133e40687ce86730ce458644cd867e058a25cc7690c8511de452885c83a3183c44181d088bb02d42f7440f9b2e139456c43ff8a222ac448c43fd8d52013c31485df14ed0b6616e87f484b32c343f6825884bf088416c41e3881e133a0d8ca331611055e1618476811f2c24276887504ce0b2c21280a3011e15fa004c623001102265118682806f00444d7400980121d4a019c601103d00262a18b0d08ba00cc004861b146a0b72004cb0d0a860a8458582c116260abc158853f0a722c0c2aa86a50012096c386816302e2057c575849b052a0a6a004cb0d0a860a840198b0b085e2c4c35282c1053a2c2429f82690a722c0c22e8555006e0d5c3d786c300120224586854307fa0b72044c82d1072058c5358a71121e180c55989a9134a0bea01bc2a1161610bc35282c1055e0ac414e8269006e296c16e81710a66057c575849b009a182414a8329121e180c1ff810b0dee265c0d887170df500de1508b0b053a2c2415782b1105a058c19081711036057c575849b052a2c24538898516220ffc30189951336078437b82fb143e056a019c6c316260abc15881bf08ba2c342a1853f16de0b74589826914d22c2c5d78555161e0b04234829d16122c34150826902c60b744ce842906961fb42b384a90066173c08086ad06fe0f941e683930c8a03744e586dd03c6181c12f82a3099a2a4c4fc84b902ae022401b84ec8b4312a42294009943e1e3c4b08008806f212c0944033853a2c3415082c1161e10a41a5849b009a182414a82e9065205cc485803307ca02243f24033870a00cc1c98505006d159e58785670b412dbe5b9829b16260abc158817102be14e4581805f16dd2dce58982af056205c40af8b0b0aaa0a544d74b7185aa2c8450d886a96df2c4c2aa8b0b055e0ac40b889af02bd2db636287ae96d703640f0472b90c21caa5b4ca23122a07740b343c7818e166c1e34b6791ae03a25b2c31d062909165878f2f1e6e1e8c26281a1048a07ca59fc267167e1bea5b1cb0907ca12a419648198e5e0f4a0a1c14310312c1e5838b0e88bb2a9458643a985aa1174435415d82ba0ea2386c05b05ba1c32548c64702160f941be47d187ba04e427b408b961e29e44bd808b02ce2f543e84861952221825b0c80d0e8d2d7e25480a88cdb1aa43c6866c8867166c58683770fda0b742194b5d82c605b42e745d387e6174a1dec05307792d6e4538b1496b3155c2a3820c96af058c2ef86848a9b10bc20ec3570839073e3cc85ff039d142e58a88a5118508be581854d0a1608ba420c093108214d25aacaa515f92d4e4d082fa96a32c245088726969f0a84154829d169a2c2201bc451000600da324c6490709113e585804d089d19262208429059115762ae864890772c3c2f0883a9433093c50c483b90761f0c0b1445188a22c325a6c26704da288c25b867294fb))) (q (ReplayFast.packedGroup 6 0x26c41608b1308360d94575441b8582106c5888b1300860dca20dc42f083512c655886f102ce1294258855310ae14c22a9cb1115621bc413386fb05f6167c4a687c302c6180c36a87010c1514c62a983be817317ac05c441785522c4a1fbc52b16222c344f5853085072ac435d410396222c4c1a58683050625ec4be897f13a609ec08142838cf22c443008b1306961a0c42382c1161a1fb435f82830cf2180458888eb0d7e211c21482c1161a1fb43b5800914f21a8c4cc89a313d226841508a231362105c03c8a728507274c1fb88af0de2099c368899914460a0a368cb1114460a0c1508b528d7f2c44589834b0d060b044f586a313a627941fb46a396222c3451182388d07062435a89708a572c2c587852b03121ad44b78b128b6b01ac2da466b941a191a295c52b162a18045888a23161a19ac4c489870e7919ae33a81e08a572c4c2958b0b161e2c44004896f030d14ae5878b131616040c5898b0f0c022c2c47589d300022d245884103962219e45868ab10d761bc458689370c0219e447582670292211c16084a9054214ac5868b1115620d2c3f6800107fa1b440b18a5314a212c40b3866b10b600fc08182fa8cd708e43958123066a1562295c96f033606642e741458d5218042958b0d16220dcc44c81448a5718042a38b0d16162c4433c8b0f0a561fb44068955162a0b0458989d307ee23ac45786f10d76099c511886a8c03211c584448d8e2a12321b9c4bd06e517f60498a9c80f301d403c84a510c209d42cd894f15f517561608429115109d612d827505f5123624681668b5f26fc3e8459f928621c4276457f8a8e14ae56a83f08a3f14ac27e40779caa147a039c07700e6191a2aec9ed1461154e301898c8a571a8c413445580ea115228fc78f0fa5141658485eb14f22844510872700d629ca26ec0dd084507c6589835703e1133e2f5864488cb17a447a445580e61622219cb1512f61a0a036c06100d201b40454425967e2c22202c80b05010fc644d84ce879f352c402817712090e4634784dc870b241c44785c510f50e0e0f6859886f7284447387ad15be059a1b7c81d12810d4e0298808864f1dac4034317881e360c578428d962a27fc19e4289907a200c0c4896e84631eb40b384a70ab907e619a833a831709940b3414b8b8213d42bf414796120bb419488b481bf08c4585407d8c4626ca000c42b161601f458688a10fce034c581809915520a74584880b00020b0418f84750a4a1d6c14a82b1037e06a42e787ff028e052c00082b1037e0a74584880b0fce010c5888357058222a418f84750d5e2a3c06f88508297099c19d4147844621b209ac76915d1037e0e6833b10fe099a069cb0d12c61eaa047c3e5147901f65858001056206fc5868a4b126e2aa414e8b0910161f9c450804316220d5c160842905be2db4224844300fa0ca449e833517320c5419d875b065e209441582670b22296404783cd11ca1cba047c42906ae034c047814107de0f4c1f5822b08c9023e1ab80df01ba100433583f080fb010c58882c100020ac41ab82df088610a45b681bf161a292c49b8aa9053a2c2440582810fce228403e82c100020ac41ab82df089210a458483e507ba0f341ed82db04b612a4167810b06fe0e444728353165a113c2e7407d811e010c58882c100020ac41ab82df085206fc49b8aa9053a2c2440582810fce2284069807d04b6167c52c8a51026a05041e983890d7d04d62fc835705822db415881bf126e2c2425487550d1614ac50b80df04c20fcc1e783890706042c3268623041a073436a82d702b6213428f407d90160a041c2838906fa042c1bd84a900f9023e04782c1053a2c244058b0d0fce22840218b1106ae050427183ef0e56242c2cd88c516ca0c5c1f584f6811f12a4186808f05b61ddc3be87ff008e207401b804d12820a544208003084a25841938454811f2c242548b0d14962aa440582810fce22841ab808f142e051c55487e711422c24405825b0b3e22fc52c8455165204d20a3c38505122c244058b0d05020df4085830d15521f9c45080010c4e1ffc023828d0006193422a868d0eb61fcc4b08326826b142444240df89ee01f43ff80df110a0a5401b40d385b6189c0a48473039a1eca03ec68b0c9a189c27b404380aa010c02d807d05ba2c3203ec7e9161a258c3d4405580aa04d42ea8b0f00fa0f7453e407d826a052409a8055108e2c242ea81470aa6267440587e9130e16445538b0f161610a41608b030696000403e800d001e1f1a03ec18b06de002451e84a905b60f945b680d30bfa0e2c5038295023a27fc0fc40558562211c58481350baa051c2a9899d10161fa44c38591154e2c3c585842905822c0c1a580010316002402a814b0c4e04e417384a90ede01f406e850512b5015600081351606051c0c58009108e2c242ea8553133a202c3f489870b222c3c5858429058210141f283dd09521dbc02a80d3108e2c242ea8553133a2c3c58582c1063e16ba202c5d50fd2261c587834b127e0c8a03ecb0909522bec40580d307ca20cc1be8b5f0216115403e864a86df211c58485d50aa626745878b0b05820c7c2d740d3961212a457d8b090952202c3f4804300b6108c194893d066a209418a8869086601d41b740558086015407380d30809108e5848b5f0845154e021805b05ba2c320c5c1bf0e61) (q (ReplayFast.packedGroup 6 0x2c2201ec2a901d600f40dd8b030e122c3201ec769000e095c58882b102722c2c2f5803d01fa093201ec00704ae2c44586828d01d62c0c154896302d20a841f98b1514f206ec35482a7007a1fbc1d1839d05aa0f0c47a861b15a22b2c5008a09140a23840ec88c6807b2c345818963055e0ac41508b11162a29e458586a9000e048409c815506622c341408b031622001c09089850a960e4c01e84a10d910e4e2e6816d0cf90cc61e18ad1159603f433e805304f2021c2ca86df052a15ac46342d585022c0c4b189850a960b542868791095d0b5634985cc854f03ac25f8b02851b2c440038b0b089a2a32141c963054d095e0dd86230ed2133a0ddc29d161105564b18868820712a43dc40eb961a29b400380eb1616048415882af02060b0c460867c8207001c585810306b62baa081cb0b000e03ac09c8102822b095c1a6410381fa2baa075c29d0ed22c2425487b8800f0aa458680eb000e05540378b0b05820c7c23a829d08162c22075c007161a03ac581811501d62c440818b0a822b045425d854f0375040e58182a105620a7415785390ed22c3458189630f1a040c4e6856f0ad606fc282833c81d72c340038b0b053a2c2415080eb11a22c5408a850b050212e401240eb8d52001c3b486a6800f2c340758b03000e258c55886a901ae19b45a740eb961a03ac536421d95620a0c10e419595062a245b840eb96160c7c00386a9161a03ac58a81f1114e11d43c58ab105061bc45a740eb88662c2c18f82a901022c340038ab10d520a741608a4700de2c24150847506620ac4157826d13a221d4437848f0dee0a54284828d06a627fc4f3808b06f213242e7400785522c341e0829d07261dac58883f307822c5453c82a1086e04e45658ad1053a2c241ea8bd5032a17a4510858f0ad615d42bc80eb1406156400382d4832b2c34585831f16220fcc1e08b15155229e41508437056204e414e8b0907aa0d6c12684750d520d442918ad11596282c3b58455053a2c245868b1107e60f0458a82a1086e04e415883d5118205b4140819488ab115402e806b0de2123439b85e312060b7222acb09051e2c6c2bc89430e0e17ac36f4393951e1dac5868b1516122aa453c82a105021aa41c9805d00d61bc424687370e7619e42f1890308a90e4e5868b1516120a8414086fb0ad211dc1c9445588ee058a21bc29d161228442f583c1162a2c3414087d7119e1d3423b43c187822c441ab83f30d5a0a74584813905422b945868b0b05820c7c21b8a5105020d841a985cf04b605b44c5873c886f2c2c58882af05620a321e0c29d16121da41e04433886610dc1548b0d15fe01bc4114437961a2bfc5888357055e0ac456a8b31161510ce14e8b0883b307642db828e884b24f437d441b80d60a3a070c50f0a490336019873c805f2c0c01780e10199105e25a85ad0b750fb66cb84e510250e1654585bf07090f6658784f908ca099a1eac3e507a50cae1ea83ed07a508461ec8437065608421fbcabb09c90e7e7258b091cc20fd447f43938c5a1cf21bbce5514490dae5878a110c5218ac3e6436990de1f6c43343278a7201a42da42fb8f9e222c3e842e799ba171c66d41e99cc229fc0f442b790ce15f42b280d91061098e6d787131b59009e02e80610bb1005e00b8019004d095e1b5836905cd07c658a897b16a907a652f8aa300ed065633a84bd15e5045658a86b50a1604520b4cb1307e60d0c3564155962a2a9c219414581ae1e22081c88d1605015602a874106ed01e6558850f0d11001e3b187810e02001a037cb0d1616040c33c876b058205143548ab105061bc4037855500122c4c14e8b0900f20cd45a7407982aa2c2413382c1073e0e4c25482a109da1d5421287bb00f1055658782b705422b9437d407984b624ea037c1450cf21aa455886f105062c2c1608103162607c41f9835702922c2427b8a870f760a845a782af0fda099c2cd885b173e255417d8b03129e01bc5cf8b0312aa216c3dd8b1305821dac214807902ce24cc42f833480df2c3c3e586fb00de1f0c0b3833500ea025c19387a6828b2c2c08182c1028a002458982630f261f1a0a2c10302420b0433c876b09822c4c0f883f306ae05245848b6d09ee0abc15886c5088210a43dd81e9161e1a5c425852d1362095c0a28169078205540ca43b9868a17520f8cb13029207c21b9c0f715d50b2658a897b05ba2d5215bc6270272133a0c9c76b11fa162a081cb0d1622040c15b82c902062c4458686c116162c3408182b716222c4c3f6816d056211c45118b110cea24740c983b8856f2c3408182b7162a14fc23b42b782062c3458886c1161e040c5868b0b1626274c1c08b03020614fc33c86b31616274c15b8a510d6d0ade300810302da14fc359814916162c3447589d3114a0adc15084e916222a942bf834b0fda04d41b983e50cea2b4a1b9c60104ce0a74254842905821dac29482b10d8a174433d88d300f2243a15bc2b70b9d0b2658a8a79154a22944bd82c882072c342958103162a2c444bd8aa514f20b24450837287c7265c4cf82fa8207040c3544145812e0b043b584c10b9e01ec02f853500ae11540fe81670b8211fc1f141038a562c44081897d06e5040e300852b14220fdc58581450a56040c588860116262c3433c852d053a12c40a2852b16160fdc08184170cf22c3458886010a5a) (ReplayFast.packedGroup 6 0x32c42f78d83010607bc19b8af10c2e18741dd8f2f1a960d04758826d0b46089c0cb828d03863b744b6889f12aa01e448582690636176c02a40ab9e860e5c11e8edd12da0fc42a082a2802f3a746c18cb1066e362c6e284fb1a9634e41d2845d1c9639842f7808315e2284c5898b0907ea07bc30b861d07762c2c1ca81cd002e288c30282d7096e12f45868aa7039a0294584887704d21f543e080ed0f2e099c1da8166802f005c0c281830b9d005e1ca8e4b00de3a747528b0d1496094c5548b0f16220d0c0e68b0909520e7c10780350efe089400b8edd127a03c401f8401103602ac13340f19c963a741cf806f1d4a3dac5868a4b04a6005c76e8b0907e215045548b0f16220d047a281cd1e5e0d4c5878b1106823d140e68e9d00de3a9458484a91ed60e7c7258f2f1552292c1298393002e3b7449e83f10ac6150438780f109260afc2ac8a170cce0e721a9c3930c4a188416e83a30a390be61d3814111da003c3284245961a3ac417c423d96120fd47258f2f161e3a747308d831172205c1228f5907920fa41e589fd092a1dd407481e70c6608dc2d382270cba08f2122c8b9074a2c241fa8e4b1e5e3a74730806509fa3ac4131826d0b460d6411382ab03873cbc57a8f37054e09142d384fd107e098c24a81c2813705340a78e9d1b0632c419b8d8b09f6352c69c83a508ba01bc7528d9713c2392c73085ef01062bc4509839f16120fd40f786170c3a0eec5858b0f087a3cbc5888f45161a0d0c1a08a4b049a3ac41368ebb04f2089c32a82f91dba227c4aa892f198e0c1c0f181b10b46065c40b8f6309561e9479b823709fa20fc131849501350c1e584893d161622fc18385cf04b617c217cce9d073e01bc7528ebb04f22c3c58883411e8a3cbc5858d8306ee22e41e08ec71d92205c00182f91ec6245c1a943c19d3a0e7c0378ea504f22c3c58883411e8a3cbc6c18377117213f440b8eb104c63d8c1a941e39b06140455f81e2876b0cd40918754874700040b1439d82b61b5200bcb0f16220d041a18f451ed63cbc585801706ee21f47638ec908860bd41f58818872712a45a287b309fa0ddc76e893d107202ae28480ab11090dde4dc88b90996019200bce9d002d0dae758826d1d7609e417243378bde2752164c8b904860aac51381d91ec60b24102433192da1ac216ccb15113624e2144c06f13f507ce7a28b11161e3cbc1a082d8807b258c01e41e98352081200bce611d62005c58640278cba0b540ec8f591eb608141e582890351005e72a81e91cd209b4198835d1d4a19544df81d9002e009c0f9883f066d03865868aa901c10d9632e85b080cb205c7b184c50c6622541ae8f3705563d34492406380ca018a17bce4b1d62398427d81c285e70bcc17b8b1e86a7131458883411e8a09b41ac835286ab289c1aa43599d3a2bd42d188cb03610a26074828886ab19542d8435386ba3cdc32a87a507690d2613685a3044e065c16c408190be2ac41e34007961a2c4c04087f9000d0b5632e82d4800f2c4c1a48007161e2c0c15882af0bfa2c2a1a4cb0d010228a45818b13055e0ac450e43378e4206a2162c1a9040906860d0865d051a0d047a14289912a131479b87a285033cdc140408181022c2a06cce610c3a2a8c30c408181020aa45894081962602041aa408b8fce1eaa040cb130d522c3404080d91552001c5878289108e2c243c68b0d1552258c1508677011502065818081000e2c3c5888b1305890cc61368ebb06ba095c32a88b903b2205c0f98f63059103665898007161e03644b743238e860b961ae88b905b3195440b82d583b23d8c10282c9898a06a2162cacd0446093c0c288ee8137079c769809a846f3b4411b42ab919a195a153c8cd1ea50a3642186568503210c7a942799d823b5a136cebf0c69095e75f8ed684171d3c30841f18c1a18420f7c74f0c1d002e005860e83b33e5c2eb41bb9f2e17b20d4cf9704150656194891b0629064e56a8b1480ab0154586417b85b22c520aec503162903d616280f482ab04e459e414596362c22096c3531615016e1918b10809f013c02d86848243016c2fa40fd81fa0cda019c033162104561a4817a81fb07ec1ef40eb87ca0ad206ccb150f622c4a020c2c3008102b63c68539082d022e1728144800f001c589408789fa1a8428f406f9612392c1bb403d85ca1ca2003c007055201ba003c0ad161600f40038b0d0696274c0f888a705620452037cb0d01d62c0c4b180ad161600f4003829d1612021c03784bb0cf214e458a82c90db629e42ee8b4e810f2c0c4b182a1053a2c2455b87ed06a20a0c136812d143e21c4437808b053a2c24150826d10e22c0c55b82af05620d441b286c508e2021c0d48295118e07bc0ca85ab07b1022e58a86b514f22a9404583c30a0e1c4456588c704f2057430985b6815b0aa40758b03097e03f401e8b1106ae0a74150835b0b9e0d441a180eb015a17ac58687e102da2c5458482811606258c53c88f508ce048406c867710ca0b9441488250325048658a81bb160502b65868b110d5200f41ab8b15053a2c241508281000e0d6415880eb16060d441ad834315de173c07e815514f20f0c5688acb04f22c2443a816d161609344b18a790ed217ac321869306d614bc36f8829104a058c2ce80d908fa11bc056812083771a4c2664121852a0aaa07ec29d1422))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3474e839f0f162c2c58484f30afe188c3b78b0f1ed603bc7a28709160602ac04981150b9d03be76e8b0f06820d0c585843d1e5e1ecc077863305ca3ac43a140d39d3a352c6588d39074a360c19b8d8b09f628c400781ed1b8a166458985ef01062bc455d8b0907ea398472581ef0c2e18741dd8b0b009e2c245868709160609241ca80ab829a053c1268aea809f3a740378ea5073e2c2c0bc8b0f06862c24254843d009e189c1ca824914962c32027c0ab039a1e641ca847316062c34027868b01ba19343db810b06fa09bc04987fe81571ecc0278b0c81373ac41a4404f82f22c3c1a1843d1e5e292c124839508e6053c0a680ef110618cc4dc82271ed607cc1208eb11d75008e5888605144604ca007cb1316122c2c587843d001e1e2c01183dd02121cd40cb875115a22b2c25681c316222a6c30287f106a2077c0ad82a106fa18fc13a4023961a2c4c007804f15a22b2c0918b111d3a2c241fa8e611c9632c42f78d83010607bc19b8af10c2e18741dd8d8b1b2e36846a58d39074a13ec4f081ff073e2c2c587843d0ede01f4311834301de18cc1a08f6b14961c3476e809b029e0534103824d01a6000c25184910f6e042c2e7802306dd026e74e8b0907ea39847258cb10bde360c04181ef066e2bc430b861d0776362c6cb8da11a9634e41d284fb13c207fc1cf8b0b161e10f43b7807d0c460d0c077863306823dac525870d1dba1e2c05580d2809f2c240078567117614fc0f0800f137a331c45d853f14962aa4589862300fa1dbc69c8b090ace2c2c587843d1d3a0d0c1a081271d6203bc04d8f4514460a6c00486050fda09a414a89e302f6013c27583b302162c1c3ff4127961e0d045898343001e26f466388bb0a7e292c554878b0c4601f458484a90ede34e42b38e9d015613f4758809b1e8a288c14d80090c0a1fb43f8826906da142418d81df13c605ec027816711be1a440a88637082618e409341e1962200cc004826902f5070e587810907ba05041a1865107a6060c41a4197804a22ea099c6c10545048e554862300fa2c24254878b0ace288c14d86050fda1fc404486c104d20db44f1850903be056c0a881670d2218e409381230c6e156440586fc81a73cbc1ae8f450caa2c3c6c18eb10e8622e4172881714a63d8c25587a51e6e225475d8ea500de290442489db0fc212540698cc703d503be27e80e909461edc40e40ab922a00fc251409b996217bc6c18083066e2bc46c58d971b42352c1d284fb13c207fc1cf8b0907ea398472581ef0c2e18741dd826d117614fc7b5870d1dba188c3c58f2f161e1d0c45c82e500ca000475d873d1d4a17fc03781df148207ac3478abe802f360c22e8244801f2c4c585800f161a3a746c18cb1066e362c6e284fb1a9634e41d2845d00de3a946cb89e11626005c2f7808315e2284c1cf8b0907ea398472581ef0c2e18741dd8aa914963dac07786270156189c5258aa91d3a360c65883371b1613ec6a58d39074a11740378ea51b2e278458484a90bde020c5788a13073e0fd47308e4b03de185c30e83bb0136288c30286710fda022466381e30362169413c80f11dba24a449e8ac9159e2fa44b6847b121601e418681dd04d21e1c3e081330751026e5878341029a053c3138a4b15523a746c18cb1066e362c27d8d4b1a720e9422e806f1d4a365c4f08b09095217bc0418af114260e7c1fa8e611c9607bc30b861d07762c2c21e8f2f1e8a015476e8929049a24f45648acf17d20c1c758830d04da3aec13c82270caa026c0d885a3032e205c7b184ab0f4a3cdc11b882709fa1e1c3d940ab96223d0c51186050ce21fb404481e1072e331c52881e3036202ac76e892915922b3c490896d10d6070c15140ef872a073415f8a4b1626005c1ca8253047e073474e8b0907ea39847258cb10bde360c04181ef066e2bc430b861d07763714509839f1b2e352c69c83a509f627846c5845d00de3a947b58aa91e5e2c3c1a080ef144618143388877014a0b5c66384b7097a078c13481b10f821694076827909fa20e431982411dba0d7414688951e6e0a9c3d184ab1ebe16e452e85a681df2aa46cb8d8309f6278458484a91e5e3a7458580551dba24a449e8ac9159e2fa44968921061a0be45878343087a3b1c764882705ea0bf43bb872f108a20740778a7b01d10be631989b9044e3ac438e8ebb1e8a2c3c1a08655161224f41a184a91e5e090440b81f31ec60b6c25587a51e6e08dc2d181b10a02098c41c803f08450afe5888a230c0a21dc54a82d6801f05041d388ed001e2c3c21e87350ca1070e0ad850f110902ae74e85a504f222e47978817161e3ac4055826d1eb20d744fe802681e32c3c1a08e9d1b0622e4055cb0907ea3cbc5878eb104da168c1ae8af5051a3cdc15387a309563d7c2dc85a709fa20fc131849505ed026e28081e3109219bc6634055961e0d047588f451e5e2c3c6c1826d1d760d7413c86551172205c7b184ab0f4a3cdc44a835904c62d9a00bcb1316162c3c21e80170e6a0be200bc2a11b8a3dac5898017161a3a7465885ef1b06020c19b8af114260e7c6c584fb1a9634e41d2845d00de3a946cb89e10c4e026c0d68cc71606181404481e30362169413c8a2316120fd47308e4b03de185c30e83bb01561fb43028b0f14460a4431381ad198e2c0c0448aa709f634e46cb8e9d1cc2) (q (ReplayFast.packedGroup 6 0x5c49e880d11b625b4212809a815f0c041e2826a81371854057401785422c2c584801701de0004007809b0c4e18943878001060218540c3834b084e22bc58484a914222c3449b82dd0a1e0b6c0b98885059e0e2c09280bb135a062a04dc00f161212a4508882101562d4403584c31dba3a746c18cb1066e362c6e28d4b1a720e9427d845d00de3a940d383f50bde020c5788a13073e392c0e880d9077639846cb80f113c214040d885a504f2049c0848cc703ce2bd47b5809a824f3b7445c8dc501e213ec6c18d9713c214040d880ab161212a45088821034e3a745888f451ed62c3475884fd04da168c1ac85a704860d52077c4f3161a24dc09340ab896e02aa00bc2a1001e005c0778627026205e44e4813281df005c5848b0b034203bc09941a1801e2c242548a111042005c5118edd1d3a360c65883371b1637146a58d39074a13ec22e806f1d4a069c1fa85ef01062bc4509839f1c96074406c83bb1cc2365c0848b4501e227846638b510a0201ac0d884c30b4a079c13c8af51ed6026a098cb0902121814581809902620e5438781cd10ee2c32099cb0916061c2458640179ed6005a077c179139203bc5864131880a2c3204dc8b916120fd47258e61161a3ac417b84fd04da068200bcedd1d3a360c65883371b1637146a58d39074a13ec22e806f1d4a17bc0418af114260e7c0e880d90776003c7a2809b02f2360c0078dc51d3a32c42f78083066e07445788a1301b20eec1cf8d4b1a720e946c584fb08ba01bc7528f451622069c00b8627178204ca04dc4fb034e365c098809b178203c20d3c3410575068612182ab1e720a9c3d1823b145904ce76e8e9d1b0632c419b8d8b1b8a352c69c83a509f611740378ea50bde020c5788a13073e074406c83bb001e04c44e48a4b161904c658484a9142213ec6cb809b04c61dd40e9872704ce12dc13284d7135a15c4167401786822c242548a1110423b740988ba1002e02ae58484a9028a1fec34788750155026e4f0809a82630d0476e8b45002f2c3475884fd04da3aec3a1801681e32c242548a1110421dd40e9872704ce12dc3fd868f015715c426b409b9d3a14040d885a504f23ac413683590591005e44a82c8801f005c587800f03122c2c4b78b12802f003c3618b13053a005c589404f96221fa40cb4017802e2c3449b4017801e06245858b0f00aa013c00b83b90265005e007818900aa013c5878001001e062402a804f14aa3dac658830112da3b7400b8b0c80ab08840d3404f9d3a360c65883371b16352c69c83a51b8a13ec22e85ef01062bc45098b0903a203641dd800f03122c2c02a8133009e02ac58187091619015602a8edd1ed63a746c18cb1066e362c6a58d39074a371427d845d00de3a942f7808315e2284c1cf81d101b20eec0078d9713c2026c58640559ed63a746c18cb1066e362c6a58d39074a371427d845d161217bc0418af11426074406c83bb001e06245858b0d00aa04cc027870901562c0a04dc96d0d8e0a6418086cb179e2c24254880d127a0c340c48b0b161e10f474e895514961f9c19d886f10ea212428081b10b4a09e40cb8343068203c404d8ac9159e293c51180d3133a08cc1d9837f08961cb43bb84730c4e23c444e40f18fce20344aa833b10e225b42548b0b161e10f41a183410136288c13480d3133a08cc2b1851b076604c4078837e832f2c44134819081e322f4225409b9e5e3a747a2809a815702ac4e44055801e32c46cb8a4b002e293c0cb8d4b1a720e9427d8d8313c23a7419b8d8b1b8a11740378ea50bde020c5788a13073e2c240e880d9077601540848123198e078c0d880f0832f2c44302862e83232c44511805a81e33a742f78d8301060cdc5788dc514260e7c6c58d4b1a720e9427d845d00de3a942d282791612074406c83bb01e2048c02a40179b060cdc6c58e9d0bde020c6e281d115e2284c06c83bb09f6352c69c83a51b2e005c0848cc71606181451189e108ba01bc752839f1612048c0f181b10b4a09e40788f43047a0e5a007c00f10bd05467978b0f1e6e0a9c3d184c503520684102400f801e0a74589413f96160b0c22741098c0a288c25f879905ad02be057816281a72aa451187ed0c0a09a44f1400f961e2c4c0078b1506962c2c16086d8801f2c245858b0f001e034c58983a7027e05445868b11074e2c3c21e81230e122c0c0498109069e173a084c56700660b7458887ed154a288c587810907ba06441be899d056209ec066847d028613a40bdc607073105465858b0f087a1cd40e1413f887a05e439a813e81a72c34589800f01a604cc3c5800f1612034c5888b130266048c69c81ed1d3a360c7588f2f161215fc76e83f51cc2392c65885ef010607bc19b8af10c2e18741dd8d4b074a362c27d8a3115760e7c58886231446077427e863306ba1c246638b03154a3dac7a18b0f0e8622e440b81511d763a9403781eb092a130c1e482bd05aa2944004848282a33d0c32e84fd0ace00cc16e857f1dba2c447978b0f112a009c79b804300121e8c7a680cd095613a41f48f5e82672c245858b0d024f2c443848b0304920e54077c14d0e122c0c04985ce81a73a746a58cb11a720e946c183371b1613ec518800f03da2c241fa8e611c9617bc04181ef15e2185c30e83bb16262aec06980ee82471fb451182a102ad04562e5843881df) (ReplayFast.packedGroup 6 0xd2c5298187058210fc1958255032a0cd41978333067222dc14a803b00a213ac17782eb0b9e09cc02b80fb02ca00bc2c44027804e03dc04985ce804f2c241fa8e4b196217bc6c18237010634e40fd8af10c2e398430e83bb1b162c0c0e988d90ede331c7a18b11161e365c0988da1073e09b40398f591eb627cc4fc83cb01da116c38c80e909a21d0c5208289004d01ce58483f51c9632c42f78d83046e020c69c81fb15e2185c730861d077604c41cf826d16221fb42548f431e5e07841728873143628343a188670c8e01cc04340759606074c46c876f0ea21d4c150823d16222c347588b0f15962b4458484a90b060e14054830d07ea392c65885ef1b0608dc0418d3903f62bc430b88eb1cc2187456a8edd1ed63d0c7978b0b1d3a0eec1228b11154a1fb458188d90ea6093c0a4873f11d61dbc5e88acb15a20d2c5288a53058200fc15b83730472130403a86e5010204540b3424583c203dc04985ce83c3360c65881fb1b16331c5818d97026236841cf826d03c20b9403787430156209c26884e1148108f658484a909b908ee0b188910bfe1b520ffc89b1552255a0a3c25b028d04c66c18cc7016a362c6cb8da1196217bc0418af116062aec0ff813109a108de04181ee822b172408a423384c213da117c7ad03d908560c3833c84133d147978b0f1d4e3aec13c88b9102e3d8c25587a51e6e2cec57a405b80b6058a013c02705fe049a013cf2f1172205c1ae8b0f05ca009c034867e83db2a4432541eb814e1fca095c12b1641079e0bc80930ffe27220f1c2fb03c30dac3af41d3801e0aa4589405b8fd6016a0e8c35f0cd62c820e7c6c7039d070e65883a5038628dc69c41c3996216ca0daca5f064506864b08412831718241668b1311f2173a0bbc54715aa120a0a9cb0f0686000c57183af094612441f28ac6828b2c0c0b3846b0a0e14f42f983088267288c30282d682630b9c55f412791723cbc3198895044e054200bcb0f068610f41d281771a72036c24a83dd06dd003e5898b0d002e2c2c0078b1514da1a9419e4017802e2c4a092c5390f22141c2d5844682432c242b3840506422c143b78623095228443228b390bc209ec39e82dd09d20a843934017961a005c52540f187ae0fac1e94017802e003c5858121031205e43c580f1004a2d0409240f1824205e400b80f1001d048600b8b0d126e003c585812111f62464012897316820734092cb0d161210142b38aa90c4601f430a88bb09520b74057816315a22b2c133850f110a05cc0a98125096e1a3c34c84d70b8a2b9a092c2a116a1048600b800f053a188c3b78b05161a2c242b38405142212a432283211602178416e816304f613a41508b5081e301f414e80bb8c2a1b0c3c58b051612159c25480af05422d4200bc017001e2c2c58a8187067a2c3453640ab892a0b9c41f409b9d8e3b2417a82fd07d5005e589829d1626005c5258b0c802f026c47d809b02f2005c007896d161212a45088249101a24f404c89c9042611cc31381b511ce0a942a08422813702ac04d8b0c8157292c586409b801e2aa400b889b12aa2c24202809b14760504110880d127a051404c897300b21c74185850f0e1e2aa444d8b09080a203440a81630b9a27140908523134a109204dcb09002e2034007893d028a2844254896d0c2a236c08b809b02c6059c2f388210bf20b3c313877f161a21dc04c8058802f005c5258b0c802f005c0bc8b0b1392024c0a685ce802f005c5258b0c802f005c0a0822111aa06140c185ce802f04cc1508edd1d3a32c42f78d8301060cdc5788dc514260e7c6c58d4b1a720e9427d845d00de3a946cb89e1001e049431380f10a0206c42d2827911722c242548a11104202ac00b8f2d029a2c2c0a7824d01760a845848a110efe128c25481b51042352c6588d39074a365c27d89e10c2a3b741fa8e9d0bde020c19b8af11b8a284c1cf8e4b03a203641dd8e6101e22d44280806b1ed606c426185a504f222e409880991b2e3b745848e9d066a173c5868eb1162e05b420284fd04da0d642d181630b4e0d7479b8aaf054e049a098c32d11b60b2c211899f1d92121c7ad8633112a331c1ae8f3703ce0a3409840bb8132074406c83bb161a3ac427e826d06b2168c1ae8f370b4e0a9c05d81cd042606142e740bb81562c242548a1110422d44586850914da10147b583651e8a0c3c05d869e8267292c5864131854e169c51741279e8a0d92092c099024a02641ca81cd1d3a360c65883371b1637146a58d39074a13ec22e806f1d4a003c00b8f2d0efe049c1508625161212a40078a11059e185400b8131161a02bc2028300826318942f38b09095228445a88267096e09941f189911352082458687710cd221da093c2a11612284425184a9059e179c0e68d4b196234e41d28d9709f6278476e8e9d0bde020c19b8af11b8a284c1cf81d101b20eec07887270a0206c42d2827911723dac5868eb1080a29b428484fd04da168c1ac835d0b4e3cdc15383651e8a0c3c05d8ac0824b083c0c281830b9d02ee25e8300802f005c58940af80d601745868aa905ba142438e8bd90605005e00b81410a2e0ac43a58a4b1619005e0078b09142212a400b896d127a203424c881b11b6203c4c989ab059e1dfc3bb877d01762084313870f015e061c46a8215039a08ba057cb09015d02ee584800f1422))) (q (ReplayFast.packedGroup 6 0x26dc39e40659612027c0328b1301de2c2a033c7ed04ce11b45ae405d8e122c32028cb03097e258c02e8b1316160b042348b0f080a00f41478067094a16b402886530cbe19642ce848880bb0174035814480cb04540268b090d5e019458881210ece07344798a99041a084c313816482430a840268b09013e04540328b0d0d5e2c44553816104ce288c30283970fda24dc3a381571616059c16083b480cb2c4c08a804d0d5e027c5848131000201943818b0d155224dc43f8885039a2a6428782130e1e0592032c04d022a1abc5868aa902c20a840268115013e2c4c0988001161a2c240a1814702b2331c49b8d9702420fd47308dc51c9632c42f784e504160c9430e83370ec2103c509895f15560d0427d8d4b1a720e944f6841500de395417d8b0b05823dac758805709521de45258f2f04ce00d43138119127a0cd474e8edd169a3a941ae8f4500e63aec32a88b900c905963bf81da82c314243828884823310a4554835716121d5418684ed04b61eec50b893b03da0ecc34687ad0fc2046419d896112a6136a01acb0904ce0b042348449026e12a41ab803502c224f419a8adb0e8e1cbc119416196121d54276825b0f7624ec1c484f682b30e040e7848b02c5051e525893715520d5c35784ad02822a643748035041e1bc4129822b10722c2c1608adb026e03c20a1c3570d5e20ec58584ad02822a641608469026e22bc2248b0d126e292c3788839006a083c56d822b01e104c65898115009a1abc5848b0f10762c2c54c82c102621b9c457854c82632c4c584804d161e20ec0a18b09009a0454587883b1532027c0988b0c828728ec58141378842110c20e4131897e1abc554838112c6101437881cf077e121c20b828e82432c4c4e08a4b16190456589811512de2c2a08ecab10c0a1e2c3ef4115961a2c3c536833d161503b61548b1281bb32c419b83cf13da337466d80db0b8205d206bc463161d01967978cb11e8a082403284d30156135204fc2a9162502761b18444812f13bc1784087834e3cb203ac5a5112501ce265827880af3ac4136404d80e603b4589849d001e0d84158825d009a05fc585404d80e62c4c0768057093a003c09c83610f8e0ac412e8a7d07c203741f982af05422c2c589835716120f54217833d0a9a013436188af0892110c58689f5080a01d419e857f02da2c4c04b8adb01e207d404f4075960601d42888963015a035c39387dd0ada1bea040c7130f3901ce06e8a6d161901a634585e70c46193a030c221126e13fa02bc0ed00d22c2c0768b13128a02741b18b1101ba2c2450884a90a7a07540e68a3b1606111443e897b115e018402b86410c7a021c2b88115001e0204206807311022b0a043c0ed01ba2c4c1b1844510fa22bc03080570c7a1904588897b085e2c2450884a9128a14f451d8b03010e03745088b1302820884370845f03ae056423f8587035d021e007832d01021f2c0b3808680d32c4c4a2809d150e003c1b087c680c32c4403080690bf61e1202bcb0901da0474589836310fa22bc58880dd088a25ec21789450a7a28ec5818221021606bc02b81fd0b5a16ac27c86050805047658880dd16260d8c222897b058210bc4a2809d142212a429e81d5039a28ec5818221023a25344a18115001e021c03981d708fe1f140b38afb12d2020422c825b1155047606e8a1109522ad42c08b5f02ce015c4bc81d680e72c4c5768072822b0aa458940fb83fe2c3207bc2a90f7e003a076c0ed01ee0cf458540f781ee2c4c0768b0b06e222bc588876f01ba2c2425486230ffa0aa40078a230cb624743f68b0c81ef2c2c58980ed161203dc007833d11b22c445818709161903de1548b1281db03b4586812101b903b60768b1281e732c40e181c511b2352a076c0ed14962c32076c8d90552003a06ec847004d02fe31880a99e5e2c3c44785d90369022e58689631142022a017c6cf114a1472013cb0f004e00bc0e98b0b162a2c4c08e82c1068a1bd40c687c6805f00bc0e9802702d22c3a017c02703a62c3c054802f16262c2c21e8b0911d62b340a482a102da0614161804d09d6023c07680f3161613ac14a82c310be1dbc58484a90a721cfc3a8823d01ba0ca40ca8335027e02fc13a84090a2903ce58682950292023c1a182a107f61dbc254843d12c603cc25f8aeb118e0c242d585ad0e72037414740f392c61e3436180ad083223a43ac84510ac2000407987f481db051c17440a9961a074c01780a9004e2c3c5898acd029202740c284bf0f6902a60e988d9162500be0178b12813f1e2c2b3823a805f2c3c585802f162a1a944b7402f83a6009c0178169161d00be0e98b09004e2c3c5818b0b005e0524047876f09522b34275809304a20a543618623103e196c323402f83a600bc5814087826e292412f81cd154101d629c8074810316b402840758f1a13c2013cb0d004e2c2458888eb0e1101ce0a482210b1a0f7402a809f069a050c0b084f680a312d4597403b81ae00f2013cb13004e2c545878b0b0d4a25ba017c8d91625009e5898b0303a623645868b110fda009c2a1853f032d009e0e98b0311b222ec0e98b03004e2bb409c82b101322862013cb0303a623645848ad51dba3dac5e88acb15a22c4458788eb0e7e1d44150807512862c2c74e8b0d1d62009c581832911b22c2c21e8753049e02640a4876f0952) (q (ReplayFast.packedGroup 6 0x5840338b1309521de404c8955101a24f410681cd10fe108c01f874680db25b43bc8955101a20440ed82670e8e0cec5d087e7051e058c19880c50921019e0048b15161a2c2401a805d009a019c5858b0909521de441d8b13162a2aa4357816112aa203444d893d125a0b64218835100da189c0ed8267067615643f0825b045d01b64aa8b09101a24f45ac81cd10fe099c3a3803f09d9019e55486af02c2017e54c84ad10fe20e202dc26900b501761548b12802f32c46a5801680872c345254017802e037201ac04d1b8a002458a8e4b161232c42f78edd006a0d445898f6b008634e441d87e50ef212a427d876103de0c94586805f00ce284c30c805d1cc20fd44af8aab149602644e489c108f20924313814f1a96084c0ed8b0b1d3a09341cf8adb00da2a943848a230246331c27e8eb10e86049c75d8ea500de277c30280db092a130c0f3843d035609bc2298347138501b658881c903ce086c21e822504de0eb4229405f961a37147258cb10bde010c3f2876103de0c94584883b1e5e13ec69c8b131ed63b740048d97081e284c30c805f1cc20fd4525895f13822aac6a583a513da105472a806f05f63a7402b8ea506ba01cc45c81f302a21c2403a8cc70362135405581271d623aea02fc2a91625010e58981410a2e0ac43a58b0d149500d601a8edd009a37140048b151c962c2465885ef008639841fa8b131ed6017c69c87e50ef213ec3b081ef064a1874586806d00ce284c4af8aab013a2c240368b0d00122c541c08a4b1392189c29b808b0d6102765818cc71392092439280990c4e084c6a581db1d62027451187ed1616048c27e8e9d073e1d0c0938ebb1d4a01bc4ef80db092a18140c883af052210f40d58b0703cd027669c8cb10ef22c240ed83f51cc2392c2f787e50ec207bc192861d12be2aac27d8f2f16223d141a0809d13be337466d80ab05ce170431880a91d3902767258e6112be395403781e280db2c34584804307ea39846e28e4b196217bc02f87e50ec207bc192861d09f634e47b58b13006a3cbc76e8009162a365c20786af1496284c4e0895f1d3a352c555839f074a015c4f6835d082a01bc7528073117205440f980750ce206c466384d50156049c7588eba80cf32c42f7876109b203cc4f6405f961a2c4c49b805480bb0aa4589404385522c4a01ac04d00122c24586883b1626050428b8043006a2c0c02e82a9162501763848b11023e22c402a404390762c5453c86af15522a6443f81610a46010c2568a4b126e099c37482a10e8e1dc446f84bd16460b72028c11b0ca101365868b09161e20ec58981411496088446a404385522c4a01ac9671392189c456400996120134021803516260144586800900ba11dc02f800114a2159c358400980ba01445898035069600245888b0b058210a43d7804300a200d402e804d16262c3439d853f0e9a017c000827b0a86294411d86d7138d017e1548b1280bb2c4c028896f161501465878b0d14da2c345858035009a2c3c584806b0679011e193803c806b010c0268b09013a00d40238b1314a2014458583b9161a2c445118b6b047101460368b0b16220b040bf4047808e2c24254804d0ef22c4c01a8043013a29145288a53161a01441548b1280a30004028814d029e097458583b9162200cc02e87ed160615cc04c81230252166c19a82a10b9e019c02f814b019101464ba8b0316160ee402e8b10808f2c24026804710762c3a023cb0d1612013404e803512ce2c0c0238709162211341508050808f0aa45894035808602745228a5114aa28e40268b09162600d4586804715321b9a023c779095217940238b0b013e2c0c073834b0bca12a43bc819f107617e416785490c5e1eec17140e78c4e25da04fc7990eb1011e58788f51422039a01ac2a1161203b402680f1161a1de4077809f1626010c04e8a4514a2295400080991076058414380350c4e05340a7825d00ce2c4408a83351616173c3a38429008e2e840a9828e822b2c44584826709521de408c8b0a806b0584584883b013204541948b0b0582231401a8b4d16210456584826710760264254834b09da00fc3b8874710b2064401a8b0a81e3027c51d8b1281df2c3c0268b091076027c51d8b12813f2c34525409d962602744b78b0a813b02745878b091076013204ecb13013a2c2a032c31d045606f2021c115013e013458480650ed6010c2548567107604d45898b0f06960004077804d00ca045458680f10a7e11da078c04300ca188c08a804d0d6a1dac584809f162620ec5878b0d126e00041a584a90e7a2c2c2ef8427051622bc226818f02c221bc3f082a105822c3c0fc811881df2c4400483a110be1cf458584ef0582109c2c08b0d115e0cd43f682dd05421d6c5a640cd8292023a061c695093e058a030c69502c60efc4814043822a0134032809f1612010c5868a8f00c22a3c035844d161e0d142138b0a80c32c44589870902820184581404380ca2c2404f8567022a013435a8b0d00862c3408a804d00ca027c584806b161e062c0358b0f162600040778b03068a15fc35a878b15521bc40a0809909c60a843a3859b16160b0409b842716ca2b6c22480f107dd010e5888023006600245898a230fda010c06682dd126e1bb4274829504ce0a843a388670b36030a077c6b50ed614e41c0858480d710142b3862d05ba) (ReplayFast.packedGroup 6 0x1e6c13f40698556025a02fca270cba017c10281a900ca01a4043879e812f017c03282c4810f021c797400b83ca002a04ac765001501e62ae8383105a1e0a039c07300f1023e3ad8b3680f33a744ee40758e2a059c2fc86fe80df3ac402e40699eca2b12033cf63037501967b18ac480bf3dac0ec405d8c3e09b202dc3bb04d9015e555863080a327b426c40478d520472021c079161900de0a687ff012a00da01dc40515b900d6400800880671ae42ed402f962a1abc50a4027833606643284023947e0fc200bcaa90fda288c4bd860502462572004c00903062c4c0c285ce801f2c54021851c80132c4c01a800f00122c54584857f1619003e5858b0d002e288c01a8b090ace002458a800f004e008c01982dd00b614fc42e402380122c5400b8aa5001e2c3c01783dd006a2c242b380270d6a0d0c302803b005e008c02e403b8d8209a406983b3056a042c36686fd05ba2674324402f961a2c240048b15006a003c01382a9002e159c1d082dd026a1ad4091811d007611dc134802f0e7900ee29f827b04d200be1df87bc802f2c2c5868016804723e40374017996217bc5888009162a00d40078b0f004605a419b876103de0f7455483431e8a3dac02e8b0905520fd473080270d6a3b74725814101320fbc2568065054213dc04d88fb151e0c5c0b0803b0c2e099c663861d0ee2005c25b83ed12be2aac74e8eb1017d008e58482a907ea39847258cb10bde1f943b081ef005e0c5c30b861d006a003c013876b00122c540118ad1159604d4311805f0d6a2c3c27d8d3915522c441a08f451ed63cbc76e875308ee011c74e8d4b07760e944f683ed073e015c1728eb10e8500be02e8b1103922c240078027004600d43a98e9d05520fd47308e4b196217bc3f2876103de13ec69c8b0f00122c5435a8b11155211dc0238d4b074a27b426c86170c3a0eec31184a9026a13941a18f6b15962b4402e876b1dba3ac401781351552159c19389630a2202b404581670d622934087402f998e00bc1cf8abb00a203f202fc4a91d8e3b2427e890112121a3c25b887509ae170c0e8405199ba336c06d8495087a039407185c90b960dbc39781a303a1011e31184a9026a1e2c3b5805e8047008c01a80091612003c01382a9008e2c3458783dd0ace2c5458580510686050427b838f056a042c366815d05ba261c4db826880a32c545528b0b0fda2c3c1ee8a230ace1ad4019815d05ba0d444c3826904f605b427481410ca2048c07f89b502f60ad2023c023006a2c24004800f004e2c342b381a100cd008e586800f161e014458883431e8a32c42f78023066e1d840f7805d16120aa41fa8e6100122c5401a80270d6a3b747258069151e0c5c554861702c22c2c74e81410c3a099c53283bb09c60a843b880e91ed6011c25b8cc7002e0fb44af839f00ae3ac4054406f8126173a034c05100ba23ea028cb0d006a003c013876b0c46002458a86b516120aa41fa8e611c9632c42f78023066e1d840f784fb1a9634e41d289ed09b2185c30e89bd198e04d45878b110686017476e8b0b1ed61a9c74e83bb1d6200bc1cf83f701fa337406d8495087a157c1d7836f0b42096c1ed402f961e2c441a08f451e5e015c1728743161e0bfc27e843d02a5008e01a8b090ace002458a800f004e2c3c5868051154a0684033802302722c3c1ee85d2804700cc011815d005e09a2028c00f161e2c440b48009162a00d43118b090952003c0138135161e2c4458682a90d6a1dac028853f15521e2c02f4067962a1ad43b584a90c460e840ae82dd130e09a455e827b09de29d453786dd0b02250c0e8405f854203343b684a30c8e1cf432d86630cca0da43ef40518c4612a40a48483011e1982017cb1502da00bc1a8805080bb003c0138b09006a0aa45878009162a01745868b030e122c440aa84ad160612fc3c885390702258c14187e10fce1a74089405d806a2c0c00780270f222c241938539055204d41508b0d160612fc2408963051d015605b85ff0d0d013e12788ee801f013c01a8b090ede01a40048b15161a0aa40358099001e01541278919017501565858035161223ec508876f09521a04167800f021629b404984c90b9d013e0048b15006a2c2458682a91606188c3b78069097e04944988963009e099c3f08863067e178432c864e809f2c0c29c84bf080a258c182850d018501365848a110f86124a021cbed0a3100d601a8043013203dc589404394962c3201ac009162a2c2401a893d161a226c021804f00aa1de42548097009a2a94038805f16be1c2402e8b030c4e272202fc7ed127a1de425480970a7a14ec5818249104608342608627078e052c02e404d961200d449e80550ef212a404b804f101a010c586804d1622017c02180350a762c0c1248545161224f402a87790952025c027880d061a002458a81a5161a226c5ac862700ba13d448985bf0b7a02dc05182c702e5017e5af8b130686213c02e86270e1e27243f38b030dc612fc168803f050501763bc81db12aa2034133883906762e843f3828f02c6177c2484055961a013c0218b0900aa259c02e405580860134588813b1626145c458805480bb1c24581404f85522c4a021c009162a00d4586804d161220443578aa900ba0584589805f12da01b4313870f00860d0c0274043961200d45868009162a1abc02e80431552)))) (q (q (ReplayFast.packedGroup 6 0xe340638203136900ce5a08b09002e2c540358b0e80532c4c0098017004a1bbc11480410b2e173a00bcb130026005c0a082af05621d2a00bca4b1619004e00380291446181400b8b0d15621fb400986a90f16188c03e87570fbe03bc584886f16160c7c16082a1118a21aa009cb0b007200a458687ed1562001c0848b03002e2c4c046831f0582231402382a1155e00fc0a7814d0b9e00cc009816d0096066c1e889490d560edc42080f501722c3a023cb13053a2c2201fc1231562288c30282e1018619cc04b8b0f030e25ba01ccb0d0d5e2c2c019c0290fda2ac400381091606288c00b8b13011a0c7c16088c5053a0a8415782b1161221ac03d81bf011222cc10e402996162c34003802900fa1da431186a9002e2c4c5888357063e0b0414e88c505420abc1588b09037e06e40198b13002e2c441ab8b0d05820abc15881bf03720a7458482a1063e2314003802900fa1da431186a901d20ee400081610e8e2e84147803f05161ffc2ef816d00c100ce2fb855b02c22c3c133871b06f500a65858029002e08545884029802e1af45858017162605340a7825d0c4e2c3455486af1622023418f88c500522c34003862715521abc02a803308220584036403396260a745844029853a173c37582a1055e0f34584816d0096066c29a804714ae228414386b1097a00a418c8411066602f4019816101922d0c109828f051608b410f8b1c80530c7c00b8b13029a053c12e835701da2c3c05582df05da112401c802900c5011e00b8b13029a02342e7819b029e0a7458483cd054209743758b0d063e23143138aa90d5e0d5c24280dd039a1e645a18213160608b410f831908220ccc0b087ad06f62c743254017800e014400b86230f1618140ef8691026612f4511836d0eae2c5455383fd00fa2c3402382dd00ae2c541fe82dd0f161abc02e805f15a207da02fc7170a7e1ada02ecb150d5e2af4444875310ba09a202bcb0d12a60e6a028cb0b002e2c44028805d00be392c73080071a9634e40e384fb16322c4c3b28b15161201cc3ca84e500ea331c0438abb12be0fd404a86170c3a3ac45868edd00fa1da4074834300ae1da4081405781ae015c06688b90e860e7c74e403f807e2d12043c513014501d65868aa90d5e2c4c003808b0d2603a41a1807505ba05c404f81ce80eb2c344b1851100fa188c3c5810f02e6021c311878b016e01d401f80d4810f2cd42a585ff07221f7a01fc03f01b501ce5868aa900fa188c3c586af16061bbc04584bf12c6152c2ff83910fbe0a8420d405f853a2c4a02ecb0b162a2c345548017040e2c4c0a6814f000e01f43c586af011a0c7c14e824d16120a842e7847502da2be414a805d018a058414982670bfe159c0ce405d94962c32028c0170f162c543578176802f001c6a58d39038e13ec58c809509ca37140288a13046a036405d81091606331c0608087002e02ec58a8aa70d5e2c3402e829d1625017658480891615005e003810916062c2c7308a7f161a026c58483f51c961e842d78eb100ba3b743028b15154e1abc589812300e622e4121809d0152005c797805f16120fd40468e9d13ba3aec44a84fd0e06088c1fc409d811a11e402085ce81370a7458940898fda001c302862701122c4c0a6814f02122c0c511831f018a093423a82a102c219cc435854913e227dc0ee81db10e21e6c13840878176021c58a83a11446181455386af011a2c3402187ed12aa039434d88610e2a088c1fc40879616001c3028a230c4e02b4589814d029e2c5404383a1063e093458a8aa70d5e2c34021809b0fda11d444d809d0d362b244f1840710d609f407140c19b8a166407380a2817702ec5854051838e2c6402840bb962602ec15782b1083d01565868b030dde015404586210aa102ee0788f2f063e2c545868aa9162203ac1a08b131e8a371435780071a9634e40e384fb163202543b28e6109ca0234313814f029a093414e82af0b9e2c2472583f5064a187405d80411b2e103c0b08a1301822c24586806c81833b7418a806f0b32028c66380c10fb102ee5258b0c80ab2c3444d8aa916060804377808b0f3203ec05d866f00aa1542078c0ef10762c22077c29d162503b6589829d10762c22075cb0f16260a7441d8b0880670c7c2028a110c4e05343ff80db049a05b402084750066058c0b084bd051d03a65878769020503160a6809f8082173a019c0c5006501ee03f807b0ffe0b82037c95f0f4216bc039806f013d039e2088d9681cb2aa44aa889b0fc20374070869a81c704bc09540dd8fc20432066c0cd162103164c180c4819b3d1406640518eca103c02884110c75036e253868f0e4602fa03cca6300f1035e587862309fa03a4253868f020e191c1d880ea819b2c3c797834100c90326373822312a1030e28481611192273a019ca11018600ca062ca110b9a030e38784a1104100ce0198162817f129c56b40bb8f321eca056c78706cd02ae214824b15ed02a65148b030e0a14240b081cb1571028e4028d4b1a7213ec53189d6813f22e4032c35d00c9001e5898149000e02341f388dd0306173a033c25700cd0276021807104d1026e58a889b008601c438b402f962a2aa401740678482019a04bc9eb0a9101a6110814111a9019e1138065902e0a34032405f8502017a032c06500ce07a202fc05f00d23d0c1a080d6810f) (q (ReplayFast.packedGroup 6 0x5c42ff85cf008a0a5404840c9806e2c32052c78b016e011c37c850f0149023e01a831f165611d2036cb0d0fda01b40b180b9011e0a7442a87bd1611023e04781290b22215c3e040c795c200d204bcb0d108e025c58440b1806a02c4208409580020252017c001005d011600080448057000401540478002011a037c00100dd0156000805516290196000806480cf0004033403b800200ea011c0010045003e000800e818b00040f58b1481170004045409d8002027204dc001013502660008098812f000404b408980020222043c001010d030e000874880f7000403d404b8002012a060c001118501e6000807880eb000403a4073800201ca05dc00116b501b6000806c80d7000403540638002018a05cc001169500de000803680c30004030405f8002017a05bc001052d0176000805c816b000429140598002016202bc00100ad02c60008192815f000428c4077831205e437940258b5a009202dc7c900b61c7c03b88d70b3102b64ea8805038e33140348d3881572c3451185328143028454040a982f2091c589404180823b72052c78b047500963cc8024807f001c01f40a3844602c2022c045162900ce003803281230614048409f830a225a041c0071b06020c0f282171a9500f669c803c80131ffc46e4007800e002200bc017162900be0178b14805700ac58a4047808e2c5201dc03b1629008e0118b148117022c58a409d815e2c5204dc1cf162902660708b14812f15fc58a409587e22c52044c4051629021e12c8b1480f7200c58a40798c2a2c5203ac29f162901ce43b8b1480db0b7458a406b86022c52031c8a1162901864528b1480bf1b1c58a405d8d962c5202ccacb1629015e5688b1480432c0c43c8b0c802f2c3444d8047002d004e2a38b0b00a6004c0c4800111ba00840a6824d162a1b1c02385570b26249c4918b0d00aa173c42087e7147d004e0098047162a0002028c27301bd004e02082a900262c2c1548001124e24b4111800f161e014c0198519088224ac491855705620c4415785cf14561dcc14a88a300a2014c18f844115d62c3406e8527110a0204059811080a314ec58140499a7200f429d8cc6808300d4020814111ba060c0c285ce808b1b0c023881e80832c340208b15000101062bf829d161100e60c38b150312011c007403791362c52015c041005500be36180410a3100ae1808518804f189c311820e804b256425985110b5100060008b0d1495000e2ba85770ff9000601a8b13161a0144157802b006e00bc15488d10006026448887b305420a745848001161e2844012803900a2000458780370c2a0a745848a1102da058c41784a1004e096c2b4832c80731ffc35e86c31612001c0c382231616009c0d984a904b6221c2164037806e0854585403780022c5c587402b82fa2b82001c6270c461af2000c051000e061c1118001005601142e78b1280032c4c1548b1300921af404c828500a2061c1a586f50002000c52a86c7161a0a745848b0b007200dc05e80230dd5000e0038b1311a2015c1a58051030e1bd4024802f0d7a189c04c89110f660a74584805914462c445d08b0d0856088c58580df11c60c7c0d9852106f20dd423a82a1110e2504001828e80b32c3400388d10d7a189c04c89110f6600bc028818704462d14585831f036611d415088870e5101265898059161a012202cc29d1611012600381871626088c0248051000e061c589834b0dea015c3618059005e23442158223110e2c2c471831f05521484085807d04ce11d41508b4d0e8e0cec5888ba10fc20a3c118800300b901260db8461009204042e7405d8f7628444a04059800e061c3bd8b0a80af2c4c028817d055e2b82028c2c11615012e58a890d008f2aa4586404195522c3201fc773106e057a01ec0b51a9613ec03c4039961609bc06f403383062602017caa9161900a60e6878b0425009e585831f02590026589829d001100962028001161d001e58982a9000d005e38e830a800f2c3458980130282145c0038b03004a1c0c00b8605045202345588aad0d52131c1588b24800f009438180171626004c0a08007035a00a41ff8b0c804b2c4c0128027005e2c32013cb150696009c4b88b0a805f005c55386af152e2c240178b130026050428b8a230c0a023411480590fda0a841588157164a1f7c3f88313014a21dc10e87e30e021ca4069826912a6258446f89ef03ee10e413b852315962a12017c007002e0424581402983121d140e04025961e005c58980130282023411480591682212c5848029004a2c32014cb1500521c2458640299606251c5868b0f1446181455887ed0f821d744f4850902ce0a840ab4025802e2a9c357801316822c24587884b144618145898141011a08a402c87ed0f8227a43ef82a102ad005e5858b11162600941ab80170d52004c5a08b09028202341148059063e0b040148027095a0ee41508971161a2aa443f88c502c21d1a014cb0d16222c4c587802505820d5c36c8b41161201ac00b40259616009400b8029151e2c32014c029161900965858b0d0066004c5888b411612005c3548b15155200a40b0826716260094377831f028202341ee84ad06860a8427b803d0ee21d1c15884c1096e12f42cd847502ce229c126800502e203fc01c8b15161210140178163131e143c27385750e4d00e608282b5019e) (ReplayFast.packedGroup 5 0x2c3c019800b10a60ac401a807f16262c2c11180530066023c21e82af00c2011c3b9803f049a007c42082130fce0112005c035162601fc1578223031202dc0028213001a007a004c03500fe088c3b98027092e01e40b1400394222084001811702ce1b4c00480be800700d45868061008e01e4508800f08ae247c04c8075055a1eb4001400980c2011c4c889a90169001601a8189016e0022000c035000a033c01e801b161e008c01a8001161a00f40058b12800300d400d8b0f000a033c01e80351626008c585822300a600cc1508b0d00fe0184023831f01460ac415785cf027e093400989210ee6027c159882f108200a443a82950fce01ac0008016804700d45858223000e014c01982a1162601fc02382af063e028c15885cf027e09343b9801f013e0acc4378875036e084c14a8081016e221200dc035007a2c3403f80610446011c0118035161a00140678049007a2c4c00d8097002a173c03c896d009a252a011c0c10072003c109805f16260ac400a801f0112008a00dc03505422c2c0298b1300fe0abc18f80a3056200b426f80890036005400f87d88037016402b856702b60292005c0130129001601e800b162600140c181850b9d001601a8b13161a01fc111801b004a00d403f8b0d0036093c129823f16262c2c18f8005000e014c0308223008e02dc060802f00962c3c2208351006608441de81b704e61dec059808f00fa042c44387f7010e08c417983ab1621009600a820f029e007c0098094803f2c4c58582af00c9006e01a8b1316160c7c030822304260864060814f029a0abc587815f04e604fa005c03500361c7c024803d162601fc1118063009e00d40488b0d000a2c4c585807f044600a40058097016e1ccc3a98751011229b400f8b0d00c2011c0a0814d06f6023c38e401f8432019c0b880bd06f620bc04e400b806a001c6c18d4b03ca002c585801f0036392c048816f1d622c345898e9d00fe018411180471b2e371400a8069041e0c94313814f142202b4254824d0e160c5c41082a11426186402d80bb011e0e7c0558f45004a014479640bd806a0d6c0b8807f044600a409e860700e61cf2033c2af0562019601a8053049a057c37580bd013d00963a18e9d00ca0094144806680cb3b7445c806481770aa45894091806a2c2c1118b0f04e6014c0198b13063e04fc2e74063830a060c2e78b12802b00d4008801503060022024c29d162500f6589829d1611009604b8dc5000e360c01e85990092331c01289da80c32c2c589803500a60c7c04680bb01920a7418a82b1055e2c243b98b0d00c2018c06680450fb2002405e8090819b2c3452540458e7a))) (q (ReplayFast.packedGroup 4 0x30a000c0351626003400082af1439000601a8b1300fe088c000878b005200540c285ce8003000c3028b0d0fda288c58980010302018402380c500e604cc00284b7097a1f040b3812900da05c40478b0a80072c4c14e800f161e2c4401a8b0d161202240068b130006000403f8061000e088c0238b0b00a60abc2548773002e00c4008816d0882007c005800904261d4c057400f806a001c000800d0446041c00782af1625003e3b983bd161500361588b1280072c2c01a8b13012e008c00788dd0c4e0104009807f0446084c0e6801b161200342208061087a12a45878079105e2c34044806b0056027448d8002801f00d400d8e4b1b2e001c6c1800111ae07c404b8dc5064a01fc011808315b2284c30c8b130446084c1278253047e2c24006801d003202b43858599161610f421a843b161e3cb415c816f00f202ec730806f001e3d12011cb13030606142e740179182005c0af401b853a2c4a00bc183029a03e2007cb0d00e2010c068400d806a2c4c0008223000e2c2c0298031030a060c2e74005826612f405c4001806a01841118b0b1626014c01e8b0d000224f42bc8569001e00d401e8b0d000215a458982af0af6022400b805d000a00340044017806a00f45868b13000202242bc8569055e15ec0308853001205ac03c8162801f) (q (ReplayFast.packedGroup 3 0xabc158847d001a000c29c8004801b088c25782950a1a126c2e78171130200ec587400b806a0282004c0011616024c15780c6800b00045858b0301260abc06340039626000c00080351616014c0bc808d0446005420888dd0426053c12681cd0b9e1bac29a8295070d000e0008035012e088c00180a901620152001c00316822c22001c001006a2c3401b8097082202145814001961a0004581809b00022c0c3cc8047161a258c2888061000605cc08780050bf20b4c0458486800b00d40008b03011a1e640238077014e164c46e86271665000e586800116061e640308047016e01ec4b1808b00421d4c2a7854b0196) (ReplayFast.packedGroup 0 0x2c4c5868001006a001c0018009000a12fc3c88b0b00a6258c14e8b090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400001080000080a0002000000004000000084008000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400001080000080a0002000000004000000084008000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400001080000080a0002000000004000000084008000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 75, 86, 91, 122, 157, 173, 175, 183, 207, 212, 234] 0x400001080000080a0002000000004000000084008000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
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
