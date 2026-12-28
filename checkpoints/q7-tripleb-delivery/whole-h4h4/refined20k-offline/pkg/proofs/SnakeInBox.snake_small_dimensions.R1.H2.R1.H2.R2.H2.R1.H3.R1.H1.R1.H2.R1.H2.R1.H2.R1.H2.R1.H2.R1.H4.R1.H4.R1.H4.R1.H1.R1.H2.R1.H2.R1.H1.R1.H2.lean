import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0xc21742d81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd5da4346)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61b43584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6d66234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeedd63aa)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646a859)) (.fork (leaf 0xea19431845) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c578a7)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe2dbe37a)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc758723e)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f82e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021fc3d86f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdcdb224a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b43582d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbfd782ee)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12d8aa)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe7dc8250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1021c428831) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca13422843) (leaf 0xced96242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1035ff260)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xba1542681d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x720d412815) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd9dac248)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61ec35863) (leaf 0x125643484))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbbd702de)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x13625c49883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12c828)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c678c7)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1288a0)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10716f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1be17c2b81f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3345688d)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac678af)) (.fork (leaf 0x2022043e879) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x610a212422843084)) (.fork (leaf 0x16e27c4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d21e434865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xeb5cf252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d638c5586b)) (.fork (leaf 0xea1942a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd259d338)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x105e04406)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c698c3)) (.fork (leaf 0xba16c2681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd7da8248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x110a1f)) (.fork (leaf 0x1a228448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf0dda256)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xda1a432825) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac578ab)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x18624c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x120810)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c440871)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x6704e)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf8dea25a)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21a432829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe95cb252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd0d9a244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x131832)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1742681d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10317b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb024a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbdd742e6)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x85)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf4de2258)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ca19422825) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac668cb)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13623445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc6250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c437851) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x121892)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba1540e815)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1025fd260)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646a899)) (.fork (leaf 0xd619431843) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17e2dc4f897)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x2022043c841) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12781e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11f80e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xfbdf03de)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61b435863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb4d62234)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214426849) (leaf 0xed5d3254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd45a1246)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10760740c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xba16c2a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e434839) (leaf 0x141852))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124818)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61bc35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb7d68236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16224447889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12b8a6)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xca18c22825) (leaf 0x114621440))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1622bc568ab)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe35bf37c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc7d8830e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xbe16c2b81f) (leaf 0x134838))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdd5b324a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x5b036)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf7de825a)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x102139) (leaf 0x1de3ac738e3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x129822)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e00260)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1742a81d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac5686d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12589a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x126645274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbcd722e2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x20238460881)) (.fork (leaf 0x1a625c49883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf3de0258)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ca1d432845) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668cb)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1922a444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5250)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0x10a16f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1308b0)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021842f851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be33c4f88f)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2022043c871) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe05b9370)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1da1b43284d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc4581300)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11a804)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12a8a4)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae12423843) (leaf 0x123816)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xc21742a81d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12e25449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf1ddc256)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca1d434865) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe45c1380)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10116f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc9d8c240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xffdf825e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1be17c2b84f) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f44087d)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2022043f871) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d639c718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12e82c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21a432849) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea5cd252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1d432835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd1d9c244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf616c1d81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x105603262)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xc217c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10817b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11d88a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x87)) (.fork (leaf 0x1aa2644a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf5de4258)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13623c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe75c7250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021c434851) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xcdd94242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x102dfe260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235464859)) (.fork (leaf 0xda19431845) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c4f89b)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x20220438841) (leaf 0x144858))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xe21bc3582f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc658523e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfcdf225c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61b43584b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214426811) (leaf 0xee5d5254)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd55a3246)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16629c51883) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x108e0a264)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0xba16c2a84d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021e43a869) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11b806)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x14224447889) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12b826)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b23544c859)) (.fork (leaf 0xea19431825) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c5b8a7)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758730c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe17c2d857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb215c2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b435865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc05792f0)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5602c)) (.fork (leaf 0x13e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf75e725a)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15626c45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe7dc838e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c54869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcf597242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xee15c1b817)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xba15426845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12581a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbc5712e0)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c470881)) (.fork (leaf 0x16625c49883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12c8a8)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ca1b432825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de39c678c7)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe5dc4250)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x108a0f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcb58f240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x130830)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x10aa13) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x17e2bc4f88f)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2022043e871) (leaf 0x145683504))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe05b924c)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1942682d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfb5ef25c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d21a432849) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb355f2bc)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12a824)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f899) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x106605262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca29451825) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd85a9248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a22c448889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf15db256)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xea1a432845) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18628c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe45c124e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x120890)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xff5f73ec)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xbe15c2781f) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e440879)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac738af)) (.fork (leaf 0x2022043f879) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdedb624c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e88c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf95eb25a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb155b2b4)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2344580d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe9dcc252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd159b244)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1318b2)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668ad)) (.fork (leaf 0x104a07) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdbdb035e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11d80a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf55e3258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be36c678cb)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe6dc638a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a473869)) (.fork (leaf 0x1021c437831) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x10f19b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1025fd3f8)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23646a859)) (.fork (leaf 0xd619431823) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c5b897)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x20220438861) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12789e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3584f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11f88e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d61b435863) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb5563234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeddd4254)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd4da2246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1328b4)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1742d84d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x124898)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16228448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf05d9256)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1101d9)) (.fork (leaf 0xea1b434865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac568ab)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc024e)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc8589310)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xbe16c2781f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22c454889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021fc3783f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13c848))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf85e925a)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3cc738e3)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2444688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1298a2)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21d432835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x122894)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x103e003fe)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x102a03) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ec3584b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbd5732e4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5)) (.fork (leaf 0x16626c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf45e1258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ca1d432825) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c668cb)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x11e23445883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe65c5388)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c43786d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646b899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de33c5788f)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043c861) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe0dba24c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc4d82302)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xfbdf025c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb4561234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x148860))) (.fork (.fork (leaf 0xc214426849) (leaf 0xecdd2254)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x123896)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1941a825)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x107607262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xc21742681d) (leaf 0x133836))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd95ab248)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61ac3184b) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc70881)) (.fork (leaf 0x16625449883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf25dd256)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6985b)) (.fork (leaf 0xd219422825) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba354668c5)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15224444809) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x128820)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10416f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xca58d240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023fc4087f)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043f861) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b736c)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21b43284d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12e8ac)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21a432829) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb255d2b8)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e2444788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeadce252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x140850))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd1d9c336)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x105e04262)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xc217c2b81f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43584d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbf57723a)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12d82a)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe75c738c)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23a473869)) (.fork (leaf 0x1021c434831) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xce595242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2844f88f) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x102dfe3fa)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23646a899)) (.fork (leaf 0xda19431825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2dc578a7)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x20220430841) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc6d8623e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfcdf23e2)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e27c4780f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee5d53a8)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10a177) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd5da4246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10960b264)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26b4359854f92be25122a6c9a502ce09022a5c99f052a01f408045498c3219ea2a3c3730c0a18dc300454583ee0a2a2a1c3cf07960c9a2a0c009126625bc4c6453f935a254c4b485388a7b1f2452987cc8a77257c4b183a68a7325244d64537916622d41874535935a1acc525830f1166252a299c879110226e2297c82f0a5d14c64368867137114be41883528a5b0c74186452b8c3222d430045278d0a290433f45258246049419345238f9626a2179c9ab103a0bcc4104521933e104428dc07f01f911ae3f8846a8a330d741b183268a2f385c71343f387e6321a282c3f31909140e1f98c828a030fcc640411182222e7227fc111173513f60888b9889df04445cb44e182222e521dac3b5171d137e1da8b8c89bb0ed45c544db876a2e2226cc3b5170d0ede1db8b7089af0edc5b744d5876e2db2267c3b716d513361db8b688987108c58744bd88462c32258c423161512ae2118b0889430784576440188022b72245c40115b5105e20b8ace8867105c56643bb957e10cc1dd8ab088fb10cc556447990b6296c42f447193420274215811488df2014235c87f10b1115e3428a370d0511362e78702886f0e4418644358c261a0a056c0ad061910be08c89a08837326464d82fb8ebe0bec4d443f398f6000463e43ed9342045401f811a87a722dc45c830e87730cf402f8344814316c405089a4876f2d941b98b66876b2e0c30f8b8487672dcc4fa8b7483e72e7c5d08191832218cc4d1411197220dfc5c9410b9672042c59d400b80162d2c59c8b3b03e6002c1f184231696044457f8b0f1642002c5a68b29166507ce58989eb1629044659d8b3915ea278457b400b886a04442118b1107c62c0c20d8af308022b8c0f983b5076e0ee41e983b3001638947118a728017002c54043b387662a3a1e9c3ed15310ee61e98aa6876f0ee455b43b5876a2b1a0f9c3f315a9044621183e303c2100420b8b25164e2c4c58a8b0f15fe2c0457a8af715de2b74567811107760edc5578ab115562a7c0f98a9c82232afc55c8abb022210ba21acb29166d10ce2198a9b06d62a72219c3b7153d10be2f089a088472c141ba8b0687c7078420d8af083c3108c21783e307760edc5608ac315762abc5588aab153e078454e442f882e2b42211c40115bd106e20d841707e62b4a20dc40115c1105e56480031595100656b836f15b10fce1da83e315890ed61dc83b515690ee61e983b915490f4e1f683d3152d0fb61f683f31c46388453843f3801629fa1f6c3b315190f8e1da83bb15650ed61dc83b515450ee61e983b915290f4e1e983e31c42387c53743e3801629f21e9c3b315150eee1da83b715410ed61dc83b515250ee61dc83bb1c3e387453643bb801629ea1dcc3b315110ede1da8a91076e0ee470d8e1914d10ee60058a76876f0ecc54243b5876a0edc70e8e1b14d50ede0058a78876b2a1c1d9c99b1505002e4cb8a7480130024517800a87330024516800a872f0024515800a872b0024514800a87070024512800a800f0024508800a800b00144e4800686ff00144e3800686eb00144e28006800700144e18006800300044e0800286e700044df800286df00044de800286d700044dd800286a726744cc89b4864f266c4cb89b2861f26644ce89b0861b265c4cd89ae8617002c4ca80088613002c4c98008860f002c4c78008860b260c0054303912a002a180c773000d0bfe3b7800685fb1db400342f38ed6001a178c769000d0bb63b3800685af1d9400342d58ec6001a169c761000d0b463148006859b189400342cb8c46001a164c621000d0b1e2fe8002857b170c00342ad8b7e001a14ec5bb000d09be2dc800684cb16dc00342638b6a001a12cc5b3000d09462cb8002849b165400142338b26000a118c591000508be2c78002842b163400142138b16001a108c589000d08362c380068413161400341f58b06001a0f9c559000507862ab800283bf001c2aa800483a7001c2a88004839f001c2a780048397001c2a680048393000c2a58000838f000c2a48000838b000c2a380008387000c2a28000835f000c2a18000833b000c2a0800082ff002429c800a82fb002429b800a82f7002429a800a82f30024298800a82ef0024295800a82eb148400441738a0a00220b8c4e1001105be26e800882db1364004416b861a00120a5c30b000905261848004828f0c1c0024145860a00120a1c3010009050617f8004827f0bf4002413d85ae000209dc2d3000104ce0be8004826305ec00240ef82f20012073c1770009037e0ba800481ab05cc00240d182e2001205ac16f000902ce0b68004816305ac00240af82960002056c149000102ae0a380008153051400040a782860002052c1410001028e09f8000812f02d4002408f8166001203cc0b1000901d6057800480e702b4002406f81560012036c0a9000901ae053800480d301d4000406780e60002032c06f0009018e036800480c301ac002405f80d2001202ec0670009016e032800480b3018c002404580c2001201fc05f000900ae02e8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1baa3ecc85914ae217a3ebcbd30d222f523eac43b0619046e08d89a08acb0dac3bd857b0ac91f4e34484348f9b149c164868d06a51f2e41c883f13711f0e03183268f8324ac3dfc8fd14b223d23b3c767157912c62588b428b3b16746f547bb8b3a37a23dcc4b116891d263a48ae88e631cc457c47b7923e23f2399c03b00ca0cfa357c247048a0c9c17386af06890c8e18f8323062a1ccc47a47b5844227dc11243399b9e24b46e843378672146419b815d08b604cc111436599de0d9467846e5984a1b9461347b39a7a20cc69f47b1867a051419f47a58d3e07bc1a98005064d1e8663082b918bd1e766198c35184a309c60c8a0d18211e6667787db19e11e5e41d89b88d9f1b3c4d24789933e03f44f280fa8ee700041c48722898f131c49c89a88ee30d144e683408edf0bac4d5476d92be258c4d582eb08b91dae298885e8ed324c434388f48e6724c44d4463785d613c422e45dd933e04144e68100897b2694121823e858318dc31e830e85730ae416089a50e662682250c2990505108e2d785e887c7187433d43b7831e0a0a1abc35713510ed6325864d061d0ece1b5856483c3191c320830e823f1ff43fc830e8223268421789df023d042e1e683c9136d042642e8a5d10b1002e1d9876902220ed42008b81076e12f4250800b03c20f8c2118b61169e2d8c5898b2902122c4c5a78ae501ba267a084caed1602042c58a8b1316a22d3c57a8af7021217744d0410b961e2bf45868b231666042c5a344a189422c745948b30897b2ca425e8b331692002c5b1476983e62eaa1d9cbbf177a1da45d683b3175d1da62008b7d09be13fc26bc1f31751100626b876909622d2420084bd16691da65af84b116862ce459d8b5d16a227bc5a744b188022ca4598441787762c62200c3bb09422c7a1ddc4b10ed21dac20084170ece0eea3b5c74915d51da63988afa8ecf1d9c4d08abb0afe2ae23b3cab900ae2aea3b2cc6d000e31ba3b1cca7000a32a23b0ccb50f2a32da3afc75f134235b42188d6a8ebf35ac2168d6c8eaf371c25a8dc88b3b16744d6474f9c0e0e6470444c39c1e002470844bd89422c8c261873107c62bfa250c4bd0e9e1d24250474f8e622bf23a4cae5133e022c5734747848e0884041899e846f08dc4d247438abe0c3c3c388588e77269430e871f0dad1ce64d6858d0e6f157c4a1473195ea027c57b472f99d233f467f8cef19e2338c5108cd88ac3269430e871f0ac11cb61ba83268e5326b44ae86ad12911c8e17c832b05b11c6e30986808e33000418d82e105b11c462a4830e842719fc164821306a50af64d5871114be208a137c9a104de0af42f54711903626aa164c67b059219fa1c2c38506f60c9a387c9a50cd21bce04a83268ddf34f469f83d1108226aa375c9ad1286297c4a44437871e10da120c24113491ba647b8a4911fd1b9e4d689751156250a0a1c3bd02860f0a371c9a3031e12b40da46c79146229418746af84860914124832706ee1abc4db41fb83f207ec18643b9868a0ee4232845d02d61b1a36ec525007203fa36cc95b1136252a363c0e7064d12a624f84a9136d1b164ed82228d8709140ac82248d8314941938039020d13a6274824904411abe24f837906891aae0fd80768d0f1e243c7830e8d0b129c21c845c8cef030c063830c8ceb26a41ab835b13a610b44d0467393561d3443587fb12b619b2131c9a10bda098c2f446718a320cfa337c283051a283c381466d903a26aa335c245047d19a611b823d016a199e12383268ccb244448a82eb0679197e387899f0822196604480fc8ca724dc33d46519b5a23646d7464f907a210c1a94633916223d2314c21f13ae088a2c0c87b110a26e202bc0570b0226a2313c80f0ba62162312c0b3064d157e407855e805f00bc4cf46238efa0c3a30ac80d0c2918866f684fb1bdd18563be885a8b3b37946f3859d12c226aa307c68314661a02306c4f1074d182e45788ad061d0d561aa89a88bcf22242f3460797b22fba301cc250496309a2ffc62b0a9117f63a08822823b04744d045f3904a26aa2f8c9a50e5616a435d85908bdf139c11145e78e6a26322f0cdd7072a37622efca0b0505176e4d082b5023d0f4669e83d11a7d17666d68daf11c2238c1a945d7823e26822e2c72b0e5e10ba08cc9a113ba0462050c63111f5027e04f80a11341170e6898d268b8335dc1c18d788b7f24c448045b99be216e22dec6d9134916ee4d484c506a90e5e1cb8dfa8b730e5c6fc45ab8b5626aa216c891085a26a22dbc62b0c32154a2dac96f12d226e22d9c28514120a022d8c96f0e5226322d6c63b11f916462c889a48b570eac50b83ac8b4b24c447c45a38c5a1c5c34586828b431a2c34789b88b3b37942798de6872f37d41cb8df68b331874463459790160f4a2cac6bf0d7a0c3a2c9c537128516464bb861d0d9d163e3c0885c8b0f202c2c3458d8d761ae4187458b915623fa2c4c6311201161e404830e8b0b269436c8a4d0da1160e443885c8ae719ec522867c8adf1f543eb89b88adb25ac4b889b88ad7118450b84628acf26a43e38a550f89158e402887f10c515864d286b712ee1b3a2afc80d061d15764d688ab11f90d661ac89a88ab71adc4d64507872e141a2acc2bb0515155e18c83130619023604685a1135514b6192852c8aab257c4d5455386e61acc30286008aa3)) (q (ReplayFast.packedGroup 6 0x25ce15189b692cb13ec3f74963852a032c0fb828c92c3269411f89e3048113ce27985ea92b318ec485890092ab0c7c064819e92931d1439e47d588721f5232cc99f054219624a3c9771349250e4d58923122e02142d5494185be0b6249ec03101920614271493b82b606e249cc721134924ce4cf82a100fa03f2496c03511f5249617182d8924707540ec8542923705a44124919934612cc0af81b113f606ca48bc1d503b20c9a48ac089074d244e06b842507f923ee17584b3067923ae04d807d0d5523964d182a102a606ca471c9ad12b622842f5419f8066067c27148e186660cd418648a9914e22a418748df8f262162209c86f082626aa46ec86f10d6267c256803d067d236e6a38d4907a234c446ccd151a3d235e4d5886b0cd92356130821a91a7267c08289d901fd233668d8d329193346c69648bb99ea342a457ccc919bd13766648ce4895712ac26e48ad985630fa3d2cc2b18891b7636e8c148ecf2ffc60a475797fe306a270c4e117dd07ce0f98bca8e9f2ecc5e5474983e62f12398cbb317891b7636e875718011b76270874f17e1138626c84e117b513660f984d9178d07ce26681f31769178600e801b133e02fc36e402d801e00341b580510aae00b203bc36f018601fc102807689a71a5c0f387a489a3134c26843bb87761d9a23ec3bb167e11f43a48b56899b0eec2668731168116762f0859c8ec31d842ce48a59b5636ea451cda91b75227e6d58db8912f36a46dc48959b1a3672449cd8d1b3522466ad8502911f34ec6a6488d9a723532442cd3b1a9522066898d2890f333ac680487799da3402439cced1a05218620d8cd487e7312c1f94847989a0fca422cc23186d21066108c36907f308c61c483997ee302a3ddcbf91819002e0058be68f43002c5f24767967e13321ddc76707762c6a3b3cb17165d130e6ff84c289ff37f426144df9bfe380a26bcdfd1c0510062008bce891710045e6400b8802002c5e8441789162eda200c76709ae13fc26f841708022dfa3b3c48b17751d962458bb88987380426143979be60e5a2cecde30b391d8e6f087ba8bc337142f047619b861782282cdc10a091d7e6df85048a0735a428145019ace14022e0cd650b821d7c6b845c18b8235f220dcc97083513f664a84fc89df324c27744dd991e13721f9cc5d07e5136e62d84da899f316426744ab98aa12aa3abcbed0e9f2f5c270cbc309b307cc5d844cd96aa11f20f9c74903e6138426c8b7716a613320f9c1f317451d2659e8731962e2caa219caab0865145e55484328987145c261874f1c19130e2618e148a2f145c398874f1c151cc62618e128bc317846ea87571b9917862f08ddc8a0b14146e987571b9514162f08dda8a07140c3af8d748a0717046c045018a021d7c6b945018b8235fa20dc5010a06106c65245038ec632ca280c761198113f627e85010836328a280c763196113f63b08cbe89df13bc27e841b194113f63b18cae89df1d8465e44dd89ba13bc20d8c9e89df1d8c65644dd8ec232ea1f9c3f309ba1e8463544dd8eca31e226dc50509b61e8463444db8eca31da267c503099e1e8463344cf8eca31d2255c50109561e8463244ab8eca31ca245c48b09fa105c5bd84dc891707cc5d3447d88fa13bc26d84cf16f111f60f98ba4886712ac3988749091610cc23e8766906f01044cf4669915218243598600886335846af84311abe104c6b0443190de26aa216c42d086226820cbc669134905361b9819702d205323cbc29302be088a3b6cd3d1a7e1bbc3cb473d80021e1c3ac873c8e371a2438d472386de01f403b46c592ba258c4af876f08c91b0e00087228ca725743b6451f809e014402b865313510e6612281590d8a1b0a153c399054e147a41ac36f013601da355c36f0d551b6636c89ac8cd726940b3866a8bcf0dbc03f838b00ed002600485e68b6300242d8455d8a261572419c2950a8914ae1b9852a90631a5c0f38b51169e17d43d28135133d20be42d8a3d10c520b614189ff050d06de0a2816b08c106d64d181b513e206da08cc119023916de45a85b6816f0dd405b46d78dae2692369c6d313491b5636a89a48da31b444d246638cc6268a1d3c3a7135520ae000873c8f8b1f144d448298732147a080c101133d208e41189aa903f207c4d54541910a150216cc00105b1208641089aa904f0e0c44b453d8a7a26a23e7c7cf13511f1e3e389a88f931f244d4482586e605321d2c3a513550ea61d489aa87570eac4d543af875e26aa1d6c3ad135520761b7807681f703ec4cf4105820a267a07ec0fd133d03fe07f899e8207040c4cf44e386d600b2188c00506210e561ca84e2837706ec4d1481b836a268a038c00300e106c60d889a2900f06dc4d141b98372268a300c3730c0108ee11d89a4847b08f44d2423984722692167c007059d08fe11f89a48cc319844d147fd8732262a1adc35b13510d461a889a88fef25244d647f3801226323f7c94313591fb64a589ac8bdb251c4d645eb928a26b208bc1171341045608a89a08b370dbc2cd45e98bd22682294c5eb134113562f689a089630024294441789aa12c45ac8b5b16a22d3c594899f0256268459c8b3f165a105c3dccb130ba22c52258c4b116721ee44cf8b29165a105c58980c116291fae0fb87e9856a0a320d9c1b313451f9e195833106191f964d689770d6e) (q (ReplayFast.packedGroup 6 0x173c4d04a178b9e285c4cf45d18baa157a0a1cb0507da050c19340c1818217444d04b0792ee1fba582c9a10246024c08d4a5981fa01cc07f49bf8e3a296224ec49d137d29d61c380cb084229d2581cbd317aa079c0f78326960310ac04e83bc8a770bac29d4aff85d6129419e4afd8366035440d4afb843a037c1104af98afa135257bc127025226da57ac725135d2bce3c584e08bcf026c2f34af1894a18da577c08f00e6086a563c9a302be2a6601a8a57831a06ca2c9c9ad12ee164a266c47d099a29dc59c46398b9618e42bc89868c2726a449b85490c26159a50ec33b143a0d0a3a4c9ab0e920e92448c9ab01122b1c278874994460e9a270c8870b9e21621f3c413085a0f9c431437f86fe0d4a19cc33914ad10ce54d8bc1133e10cc59487490c0e2a2c27044d78672135a218c4311121170621885c08ecb2a6c3b244ab93d612aa277c9eb09dd13f64f584fc90c327ac430448b9536122a20bca9b082d07ce54c8a9b03e5100654d84008dbb2a6c54c86dc95db2a6454d8748953b2a6c54c84e089b32a6c54c84d8899b2a6c54c84cc88fb2a6c54c847c9073002c41c47bb80161eea3b0c3390ec1167619c859c8a0b0ce4282475f86721d7a44aca9d1129224e54e88928a0310c42804503886235742814aeb953a3622574ca9d1b152b9e15a883295cb1724407885880bb06cc02e81b8833306540cc830c95c7267c2048a4493db0a244f6828a95c306840d1830c8ed319243b44adf8c0630ca56ec9a30532063c0d94adb8e4a191438149ff8eb227fa527c81f149e208256cc80110060c3a0a3c3dd028e0c9a48cc9a3007a0a8448c4ad78a8616aa56ac99f08122b4e01980fc95a300cc4bf4acf935215f449b87c4959b30941308c2687bb0f541ee89b695970d8c01c834295930c6c190830c958f26ac04484f1074920b614a882c958b06242504ac3934a25dc30e86d69583066c55fc2b305112af615a80bd050d2aee54c8a9b09b21f5c3034ab991421fb255bc299031e0a2a55ac33f15670d7c1b089b6956321fc4324aaf8f062ab6435885a8207267c07f89d702052aae041824704492aa60af8aa88cb3267c01e84110cb10a76278829c955300f425981bc840f1ab435889a5040e2a9e159828a954b26a467e8364952f0e5c3b185b9152d2a8e1da88f489ff244427f4aa1885a221c1a84a95921223fa3d0c089133d002e54d87a115422f0454f8a9500152a86245800a953f07745d64a9d9b0622c46c24a9b96e605845ba4a998866267a54bce0509852a5620b8400952717242d4859a93e302f415d89f0952326b44bb88ab0a712a3e2e68577130d2a364cf80c7053200c407e4a8b8fae2eba544c9a30062129c543c15f03652a16023802f09c52a0e2068415136d24ee0ea893a9503104c202882e933b290c4ce832694ff25dc455894c94fb0c3c0f08a7894f710b444183c694f317342bb83b294ef2d440958b4e84df09bc4674a75880a0ff2066c0cd0196216a539c5c90b9a0c3a305c30f0c16186c2a34a7180a229be01884e294db26b44bc85ec8d1324442c4467d935224c42be87c48c271d6418742ed8d12184c33e426f85da231a12cc25904dd29ae14c818f050929a6098832694bf12744db49db8566276a52ec68906a52966345867e94af369c45284d714ab36dc6cf8da2943f0c8418d89fa8e7f1cfc415429d8112287a12cc29d04b214a223ecb2908f9145e0428916826f04dc16744338a2e01042194a5399f229466668ce28d472f4c3518bd49493268c0c18a38948b040402d80fc948726ac04283cf0b5507765e981dd17a928f669e83e11a7d28e64d18327122e28de01b81ba946b364c6d14a2f9342027408a46f18de20d4a104c3e30c3a0822516cbd30d3e2f52515cbfb18050eee20b8bc917ba2f7c5e98bd50e62069c418851707750b364d286110d060b342de4a2985f60f1a512c9a50c221b5c1668682943f057c10e4a17824a2682508c8b713fd283e61286f1184d193e69e864f1a7d28260af8462855b17cc156866c93ff1d0441549fd865e0ca418649fb8406081418649f983fa07fc18649f5812202da4f9c9a90f92294429149f18532060c14249ef97a61a5c5ea49eb99120bbc645420984121a0a4f4c57d134109be1378820811b023407e49e196a22d3c09ac13502720c9a4efcd351a8d276e0cd828093a3014c49e47cf8ea61f3a497c905121e26e227fc2c111ed135e3b0875f072e1d8c26b85b909fd1fce49787f293931b841a949c7856a2682315c62b0c5e0c3a4e2cc031831270e2b4830e93830a044fe828685a3269430886df0dad0b2e16882cb0dad26fe25d849a937b18c432484a113451f864d080d7056a04523efc7e10fbe26e2062c0c501920c324ddc4ad007a0cf24dac23b13f208f24d9c30f132a0eca2c2c09f0b0926c648188fe935f1c244d3c62d0e0506ee4d1881b13e606ea4cec9ab05d20f2c1d7499b8342068c21b4999926e0f8a4cbc9a5048a059c4b049958c8618fc187499383160c324c8c09f013a17a24c7c425017e0ff24c6c2b30519084e3e287c905aa084a4c5c6390c6a0c3a4c4c5270d1e1a2c2da49878ad20eca4c2c0310cb124ce4cf80c5126523ae1c880c511d506060a981811049260e322893111e925fe19f8a15068525f64d28247012a08ea4bdc7090c761c0a4a4c89d1291) (ReplayFast.packedGroup 6 0x21ac3bb88628cc3198c518866097cf1c1c38689b897cb00141a94be38d622bd25f0c07316e52f6e4d282b5047a02d411b4bd9848a088a5ebc0e708c927d604189f4972f15dc5cb4bd1856a08da5e7c249048626da048c09104412f363c0886b105d274e4d4835b13a60d5a490c903124224025e5c6b30d6a0c3a5e3c7050e2e1c0a5e2c9a1017a267a5e1c99f02462dca5dfc419167d29fe3c08aac939b1ab453f45638f16158a235c78b08d50cde4e6833706812ef64d68b9b0fdd2eee27a87f697732584122870e976f027421283bc976b26b44508b7c93d731441528c4e880327ac2008a05179110062008be0940b2f4c5ea8a0517812ece6838d05071a1ffc4d545f78526035c0c787ea8beb17d42fb835297630224150821d1273281c10d48d1880a234228dc2b9051a16cc0fb8938818b267c18680c50a352eae25282e10679172e0c989fe8b8f171c2e5830e96e3076c0eb89b6948f0c9c333808700d701cc5b8806b016d23fe47f8a4711e90fb64d0842507d92ea65d7874f13462f745ef81dd17821cc25d3c0cb0532177e2ef8284974b03042af88589747078433d4ba18afa2e5a4c6c1f713192e7e6a18d450f6634ac4644b9d852a19dc141457f925615ca077c22316be03bc28c40578afe015c4d048c78c3a24ac4634b9b871a1fec4d54407880e26da5ccc29501960a0a5b5cad916d52e5e39583e296fb1fec4224ae9984a09746134aa78f221e4c2c64a0d92561622422c95b112920fe422883f184a309c60e8c11141a303a526c86b0ff621922ffc9370bfd22564d685eb149a1fb2449c19b154d1ee64d08b390f7211f2281c503112913be2818892899f133c277448b89162f824f5c40117c52256574889489fb2ba46cc441b89fa27ac20d8cd68d8f13f4669469d89fa3342280cd590a01036606c8b7c8d330f444d5864f0d3a1a643b642a5854a267a304c6c70c112dae0e38b6a9697070c0ce879316c92d0e0e488b70d0e0bbc4154689925622ac3444b31935a08045834a9b8fce0c343ea8b4a87771ee454d83ba9573144c14a80cb0336263248ac9ab09e224524a3c4f5166102a60548946951f18bc547493b9276268a554cab9135929c61508aa88227044c012810f11a527fe05d8a708eeb1dd44ff4a118efe28424dec645137925164d6895b11362512355c38b0d6e1aac04d89a48d571adc4d280810d55067e192819e8c1707243054185809e0612527c7dd070a1f8c1bf49498ad22d0a361c43907120b8c3614835949e26aa1c8c20501b20e4441a47f98ff225223a7c7650e9d2e564d0809102352e4e3c98791061d2e464ba87ec971f257c2f64b8d8d6217aa5c5c95b13592e266ab8500970f1a1c4d44551935a22e42a846a98afa19ea25bc05309c50a5e25b8828851f0a5c14789b68c130c3c0f086170d5218225c2c9ad0f262e0e1e987ee96ff2dfc4d64b819142256c3f64b7f8fea257c3568a6c96fb036c18646098c1218025bdc8ab13592de6559834496ef1a34340496792ce1ff25bac60b061d2a7601e899e8c1707140d786a90c15033e06780d306190306060899e886310c444941858176061453745d789b22a7430381dd178108864d0811b13a6175a035c06b00da08825b9c99f01061772575cd430b832bac6a985c0936b26d44d24b7180f2025c110407380e6023c1104a5d8d1a29725b7c7210e0527d6010801f0032199c4fa49e18042007c4f0899e96db1e2c443885896d71b1c3a2882a944333bc5108cf08c471e0c3114a3f8ca2368c6c78d928f9f26a4443857d0f911b564d4887f0f9d17a64d088870bd11b4e36a8a3f0da513364cf8b2901822c542664b6993420ad408d4b67831206341864b6592562d8e0f088f496c3052c1934b5f843a01d41114b5d934a303c3728b5b983230ba552c99f16521332397c72f1549076601b81d9037927d629289f48ccf09143334985933e10144cf80c913092d660d1800d064a00cc5a24b5780660cf252fc4a314bd03de07980f70f6214923cecc350f3a303c60c4b5590d61fec5578615061d2d4e14489e705012d3640288830fb128664d4835714320d525a5c2f9071224925a4c9750db12d1e4d282b5049213dc04e823c955b1fec5564b45861a19dc2714b438c5e159204cc0cf01312d064d1829910351d0e3a188588d5f129433841ed8d5e129202fc05f00c603ea0f4c1e903da26da04cc099103902e605c80bb06192cfe20789b68e671ec43998326967b2ba46cb418b9346062c5964b378c2a216c3c185949427284c1d54b358baa174c18749e593560ba44ec4117822a279408b4b338d22149a1e0c3c314320f02514c78709c127664d583af13b20ea23adc75b14512cc64d5841101120eaa1c1c3831371290602a85ba91a3104c42d48cb91a229044654b2f80960462045c08b133d2cb64d184ad164d1abe4bf80390d5d131e1aa8359098e0bec4634b2b90be11e433a400380060f6c1934b27807a06ca338c3170ce12c96025811c8bfb26ac43585fc9647027c04e85609643055c10e4b1f813e158258ec9ab0e8a256c2f949dd85d60ee23a1c78d0e8508ee4d2823f13ba08ea58dc2a104392c6620889ba962f104457f4b0f90b2237c5874b1192562c32587c7910b292c363c08688961724444804b0980720c9a4a3c0a3029a251a582c9a906ae0d6c33a89d30fb2)))) (q (q (ReplayFast.packedGroup 6 0xbe416c4a9591322a521ffc31507fd32ae5298c7e939f0d144e783428d2f26b434b88e292e711cc23a8326853f0a7c4b946d593521f7436a46219a4234c45cf86211a85067e02780bb033d32a62e3830f0af20eca585c8ab0c762c2a4e6c95f139900b6019802c822f027408b4ca780ae0442652c03309c5328e0b28518994302f414a87ea993f1494110440b881620a264ec8af1175326e06580bd01822db44d04c9988120cf264bc99f0ee217740b58524971b26b44af8b8c992b0394071833c9927265c3874c9192d21fb2647c1f7166226922ffc57d0bfd0f560ab882481af0ad406b8280825f024c09783d5016d2a7654e89a4986f30dc2c647518b2a2b6a39fc7510e7d2c2e3bc8b0a991b185c30047cd8fa60d4c2b887cc99171d543ee87c699131c7c381495991322562643c2010d6e0a4c141414b8282052a529ccdb135233141b28a52990b15ec1d94c838a0a2a5a560c1f71581320651e8327181b34f41ed8d3e97ef160443240039a7a34fc51e80030c9d052e0a583be97df209411482228e8b1d143ac882a96d713ec36c469f979e258234bc6bd0d7e1a1c2ca875916d50b1e34b869f06a508361638bee83eb07d4106867e80871ab44bb85ec805f00bc0214be982aa2b725d9c16103711d8e3ee83528c430f4468a45b98ec616e22ebc4f512b6117219cc62106710bf65f482fd0bad10ce17e8be908652aee5f482fd157522ee5d988ba91032ecc44045c39766170a0f9c2fd03e51b7617e8be90db92bb617e8aec89b30bf426c447d85fa11f2303cbe90c0d20e65f4883880172fa40058bf718190e5e31083968b7318842dc4c7f9766343a5facbe917e92fce5f48bf298fb2ecc6884c7b89ea17aa5d1c645121222843bc85be8087010c2714b798e4a15dc5d143ff87fe2de24e4c6df139131e601a802c85630554412412d856204b45ca4c7782ca209254bc6210b3a2a5a63ac03d01f531ce177877098e3150c4d54b27896a242c59389a291c726b43fd88e298df15f4131821298c7025c6314be790fa2f9a3e0c8ab0f8131b62be89310cfd1e963d284ce98d7268c01e8c6098d322ac3f24c67935a25745c64c6594360cea631c42d11060efa630c9a302aa317e25981b296ef055c5bb43ad8ffe1fec1d640df81be258257cc9a1110e2be24bdc7210d4e25ea258c429096131761318c1a97d712cc19d4b8f935a1fec5c74a2199b2288466d46218c4237b44c08dee8c4318844d247bb97d22fd43dd479d983e1e72520ca41135113ce4d684f509e6299c2f6425d84c209741934be997d208045f54adf934a304460e8ade96c706bc4d4857b16c527de23289f708c1316e30f896098b3199c3da4c5780c20c9a61ecda31a8630f262ac4c109762f3a629c0830f6919c601d8670929325242ca4c51967a3692627c7870f1a0c3a626c83706792d5e2088b56932719143e04225882208920c9c1931325312e1cc8086988b22b42554c41864e00e4357407781360e2c03b40d181a204cc4b049e385d60d12112c039068d021e3338327010e08921e2c3c513c60f1a609cbfb0c06300c5ad48cb82be304a180c2d70602232a615c2b5017a2ada609c2a11555101e208840697a3144c4ed4b8796a22d3c2fd85f913711fce44487f296c72e1c4f94b1582ae0532589cad9135509063338240954b2a9417ecb1301822c52169c2d305fa232a08fc11f105d2a7604e8bd094131a746734785894e28223bfc77f0f0a0c3a12bc51904ae2aca547c783151d295e0cd898c932300ec0228806880f26ac175889087ff0ffc203483d934600c452b437f87b620f41bf48a5933e049460947d1915608ca3b4ccef070a33c21f8c4cf185e310a119c93111ea191c3b48233134a22944bb873886970e2418642338ed22d8c407893111ea192447f89a313061ba44528c41134229cc61c82330ed231044d08887114a24c447a86471856267a119c80f1342221c43284130afa12d449882930a8a177c15c83f507f20fc42f48991046625941de82fb0cfa1f441a5879b067e2a72620cc41017a267a620c983056a24c447a864911fe15144d14c3f815608da61ec5c11b2530e65398b6c94470ef451183be8a8b0a4c2a24c2398461fba61bc8b70eb2231a61ac1f713d927ae0aa845c80f30e9c03c83ae899f27ac26744ab93d612aa26dc9eb09b5211e4f5884687e727ac1f948c792ee231a616c9fd168930a64d5895f0cd91da649888b70dd223fc0e381c90ed2267c4d18299096a30a40af81b29857032c5d24c29933e268c01e4c2394961fb2610c9ab064e150c17283ac86ff0dfc19348a5838a22e45b146518712145e17a82d889af10444d540b38faa129424d40b1816602c40dc43399b3e13f46d28339114a364c26b8d8f0ca236d21d5c3af07560b9428b4c1b9352221c1094c1785f60be45674c15813a2da2609c99f006e234a5b1c93116c51ffe1c687ff135501be1e3806f0779302e201838707f93006149898c97ff157c1b98a9a8e5f33a4397454f935a1fec2a74bfd82be0a4c4fc808104392fe64d688050fdd2fc64d1803d15b92fbe0e481c50afa2e8a5f6c7b31a5528ae619879d0dca28aa5bbc4f10439289620984090822216c3fd89aa93cf15d45bb49db9582279c4ed42cd934a0b3451d8a248d4b2f4c3528bd4859315f439282c8946333bc3f18cf08cc7) (q (ReplayFast.packedGroup 6 0x99636782650dad09be19482d8841326944bb861d0b222b0c104826584ca09ba56eca0f159a2b12543c9a3094e057c56e48cf807a062447242cb85422a1a137c8cf04de0b2c1a949e993d217a2310cccd0c4131f64548894881713b420544c393422ce42ec4397872e130a63cc093023928de4d18c81140e28da62ec9a90eba222c5674c498afa098a5dbc03d18f10f6e17d875d176d0f5e1ed83d6986b350c2804831817a20c20a9c2b3186905360a9814c97fb26a44d08725110e31724e5c72513952fd60c78ba697e71b1c6734be39a8a140236fc40f179d0b464d286110dbe0b423f1c99517c60c3a2bac9a90aea1f8c4f94be38af61c7c1f14a3b95fa0c9a34ac0c10b9e2f0c4d045bd8c3a09ba067c0cf0fd107d60fa835285a316f451d82d08d271a4c34a89b897bf015c34048318532060c4184bb988fa1cc25becce7157f33f45a1483583062afa25ec2ab09790f5e1f083d710690df602580708433268c150821916590dde69b8d4683d72f4c0f58bd484af2f3c1be837684ab095c12a8ab2958b2b145e943ab935610441d54b79838606745bc4b59802a00345fe48478022003c5ac441b908e106a1f9c3f308352186423886089bf0fcc4304397872e137a440cc7d11012d8e63e8d24968731f4691448b89162fd2200c40117e9136e62484da93032f7c5f944fb930213ec4d24b0b9772269253ecb9314f9167e2cf89aa913b24a45854745913a1d12021c04313592ae60ce8b628bef144c2fb4a118b9e2f8a3f9cb7d13591dee0e38b428ca307dc55c402d817600b231cc7350fe50b6e16d865081571dec31c40a9815602a243dc80114211b760c6887a89571b742554cc98b8223346a14ab190d62ac2597c9a1024a2cba663c07d043930060c18c0092e725cc6d641e78862351c0f3406d846e01b411f4cc3985e1e92096c12d13410dde1bb8666986b0a4c61a46698c3219a2456c6070ead1b7636e86031159272e2bb867a900f06e44e5880697532ea45f94c7f99f631fa660c99f007a0a6407f4c9d93460a640c48c6a991319146444c7988120d1a5a8c519068d294e4d184b30532310c6358ac8845b294c11645d98c0e17645ea487b81a631e2421c86710f6218a41ac1e9064d167e2cf8843106920c615d828c8bf700f4259840915920d1a2fccb51169e17e42fd85b48e5b17ac4af89ac87770eec4d045d9975e20c44d14475993a12aa239cdad1b5e176423a84730e59045e08b89a0807700ec5f544fd89fa369264ec8d9115928c666289a919b60d9464e476399de33c45188762997f1d645674cbd85f6288a65dc9a30532317a65cc677094132de15a8544996b2dc40dd4cb390d61e0442d4cb19a7a34fc1eb83df136d317e4d1803d18bd0f1e1c3810b078d20c630382fd10622f4a657c3d3195b07843df4515934612cc28a4c47988e136a634c8b118f6116a621c03d193108ce3c588a104652d860328b6097bb2f745f9497d92fa1462530c8f914c223d2422c9ad11422112562c4d317a91ee667c8c7e899726b44af86b50bd5021e04389ad115626420b6c03d1681021e4d688ab010e264c0b643bb858611c20b6c0871352267c49589a3007a26b445587e5134a2e3415084b302da192447a87950f221e4c1a084d10b2a0d7447185eb0cce13d40af845b043606c4098834d810614620b6c9a30542057c0d940879346267c495816d099605b44d489ad1156267c4d18c8f010e1084065831508122e6456283fd031a10da043c99f1232353c4d688ab191e267c4d1803d02da26a41508baf12562f04621864911ea23f43ca81a7096a26941a08abd069a268459c87b907761cc45f98086899726b445587bf191e19245cc84a102eb030453f416d933e05b44d688ab13460a8449587bf0c921e042c584b502be06cc01e416d9352268c4cf803d02da0c542598c9882db267c4d1816d0306310a0b6c9ad133e268c01e8175115624ac621864911ea23f43ca84b506820cf40b684190995310e4d1803d0542057c62f4bdb90d62cd423c437786ee2f3a59fc7310c0d2b9e5598b3f139d2b1e05e8ae6940f34f469f8c8107be0f5c0f44239940e08e24b9c9731b5d2a663038c04952f1c9435448db83ee1e5a46cc6070ecd22ee1c387bb8a860f0a1bfcd3d1a7e28f41bf471198d226b2379cccf19c50dfe421837e8c670784388462199c634c41baccf9045b31fc68f422b845608b41de42c797a62f545818375058d14764d18293158d145654c89a287870f1c1e182f70de5133e62184ce8a07181c6028c1889a300ec1b18340867302745ed41e79712225c59e8da51b6a1d7c54b41a7935a22ac4bb8aa70dd5069625a88fc810f26b4455899113520d9466d8cc5175e105c20087bb17ea302441f8c3b07e6218443c8c8f13460a4c5a58ddf1a5636f432488f50f2a1e443198c37134a304456f8bfb0c06304c6238c4309b6133c34e8ccd14a61cbc63f8c7d1a4a220469a888f11b62e2428183390b82188445d88af095622b43b3860717a62f544f781a5034e07bc0f380030682350c1ae8d31010e2362265c5150996134428e4c37935a2f2c2a749918f1608ca463c1f709ce09243cb4633935a22ac5a589a305262ed444a8b3112ee273430e88c709ea1bac3cb88cf05f6057c259845b08ba2a9c61b813308e62d7c3198519064e19244c8835885b3) (ReplayFast.packedGroup 6 0x228468c4029827a00a4056435186b601641a843ed934202741f6463782be12cc31b4c3f935a16342c943a7874e26aa057c0af187d2fbe65989ac973f1684307426784ce09b45f74501973e1402003c0071565351649588fc9a830b9c1dc49d58a322752386c70d135927564d4835913aa0d6a66fccdf135918364d582eb0c1934ee4cf8a450815320e27882e30d092fd66d88ddf19051f762898bf48c0f181c5e9869117a9159e4d487530ace1f1c3ee834494d301745344d3993560bac48a43a785be0e9a699c9fb0fd1098613087b49a5f0ad44fd82809a4322ac6904d2d8b9e34a6443810894cb299447c4d279216268c01e4d2580fe0262691c0c10cb12d864d184ad02d90ebe21684210fb101e603c8b61075d090612089a493c7256c67e42ff894a278a16bc2d705fe1f1a690c9290f1623fa68ec4f50fed0e660fb8293073106560fb819502ae246a68dc42d084a217268cc9090dd1345e5ee87d717512cfe5e089a3175a1f5c59f403b86c600ea549c6bb15251ff654785b7061d14e61008538883f26b435689770a71046e4d08129083e046a31ac6350ff9344e49588ab1619344635e852a9a1f267c01c812501fd3436044899e9a0b35142e04abd989e13824dac9a5013a26d2312c41308f10e0643e89b886f31fec4d582e9157902e64d080b9061a013c088425780ca1892123c245048e095c1bc8381064d19c62568019003619c21b3c367179d29ee1e582f714f519364cf8afd1a09192e579864b0c9a157a682c52511a51cf629b830f0abe1cf21ebc3df07ad0eae49183aa89531f9c2544187830e34124f5c4a713d531e64d0812318f1342e03c83b89a13187c34041598542199c03581590c511a160af8684949b1ddc5264a6594ca23da5f4c9a3094e2fa22b4c0410ad22c5a683c55705b131d64378c74823f2e4c08f4a13861a155c0cc44b7916224ac47f4199833212da1d4c9ab14260ea260fcc0315be307c5154c75933e0a6463a49878c3e187411b475d935221fc3c5875d0f8901d604b8075075102de1878a73130d024e1e78093024602da682c4a71275340e25a8911037134063438ca899fb26b43fd85ea900f201c4d14cfb80fa22a20fdc7d503f520764d6855f0bd50206040881c96072c0c3eb89a2960f26b435b8b0699671adc3f74c578ffe0e1c4174bf983762bf462b4bc7935a201437344a184021ac42504b1b935a25d45fc4abd97360f2c4ec4493840220b223dc493133e2c5c4d6849508f61e0434482cb8596268a490c64512422f1c4dc4a8993460a8454449c18a1a14444db4787856a27ec4e04509852a07dc55e442f88f2218c3c38b3487872b846504053862e26b402987fb19ed014e4cf842f00a6268415d8055078510be4d689a511561f9214fc9ad12b610ba082c07d0209014e4cf80530a12129424f877116360d8c1af835d134a07dc159829e963726b445587e48a1314242e789ad0ff632ca558c7771561223e27385068a13267c44786511349102e675806a8547128c28482a3081522a60af8b1a885f22a42f54141934210bc0a0852497af055c3144a4190d6188c41748c9946223224bdc46708da2bda46acbd708b905060a08a40889311240b986288ffb22d4300414182820d421a6c77104aa18a43da815d069902ee05d84e28e8f020c46a472f8b9e25ea386c5950bd509be1c7826e851f0d7414745cb86ba199a24fc49f06c30d843b8425586ba0d8c12a436d8cce0db45e744a98b960c3212dc70d0e5d095612d8254851f0bdc1ad421f86d20e5209fcab309520d12029c317027e22c402987e5134a05144cf407b935a1ac42a740538ffa269409f88b1135a01ec3fd85cf171a07dc220844505ce014c2708479133e1ddc14a874680a7269415981f7132e131467680530e1e0c9c1b0835f09f213dc1478b5e80f733ec4cf4053898a33b450c8667064e014c10f807b0fa933ee3fe8651134933e65c98958896313e425847fd827e22c43f2413f8ffa33e409f899e99f305144cf4cf7935a1ac463ec95f19bd04fe63e85cf135a1ff42628cf704021ac435e86bf06ae33b409f8053162a0b9c170830d0cce01f414a87b4827f13144d68cf70d7a31f42e786bf06ae33b435b86b104021ff409f8a1906c20d7c159829f8cce265c193870f010613e427b829f0f6933de63e89ad0ff61ff466f84f512be0b9c14a8cf703ee1ff267bc5cf098a33ac0358ced09c211e43bb874680d7199c035832698fb1ff4328899e962b07e458a41fb861a07ec58a488f935a22ac3f24875935a256c63e47fd935a269445587e486ab01341aa472f90ea1ff20f3cccd0e5e33a45a188731a6a220444781e6969326b43fa8b488ffb255c3fe4b81970226b267ac90512010d5e4438c4f0211096e12f825b064d05164d0805505860f0a09fc13f028a0d5a035c08300d51d1e209874719d63102679c05714312d6e6018b5b099d33c63a787d717b902464d08123012133ae1228cea878726842158116828f051c1e14cef90fa1daa676c04d06c62862675c15d0c512556029895499cb10841fe4ce18292199a3bac8b30ee9337e2f68a670bd52e564d08123172933764d6889b0fc930be61784da99af22c447a4b7d8d3a2df266ac01b0032007451c4cd399fa22023ccc799198905b60b689a299a31fec4d64ccb91560822640c89b0411))) (q (ReplayFast.packedGroup 6 0x1e845bb446d922211b228bc2eb068a0bfc50f4167896a129447e40df82ce037a070c99f01c2101a1f2c411007a23ea1d2c9ab09ca0f941d243bf89f625d404b434990ba217c4078b9284df0b8c13742dd8eee160a111c2dd0a2d04ee4d688ab172103864cf89ad01c212cc4d1863b094a12d40ea40e18446032c4d681750ff602f44d08927135209a413c80c701861c4467b89a5027609f405e89a104f209a4635815707aa248c48d863b1576187c28c87710e4a24ac173857f0d060c9c02b8691007201c4070897e82770c3409d8c950ee21ed41b185ca8447032c4d680bd1342249c4d4826904f203041a4822301ca28943c987910b2a198c33b85711641088e13e826904f2031c06580c3017a26841a489ad02ea1fec49389a90182088c0ab830d05c218d2111cc5f044618ec27a88ab0b621c442b8894b134a1bdc35f86bd161e25a45c9887d105e21b4331867707aa246c30f892b0b421a0a1a4c9ad0ff633da111c27d04f209a410e822316be325407182e112fe19dc28c80b507a9025e4d28519012a08f41278097156612c42148349077d24ee437833c924f1e2c696492382a231da164c793076507d616481f4914b027c04e84d593421c942e789e88423098c26a821106a50eae1d5881a907b18ac646429b8576066c05e829b051920c64d584f505d61d221f5c3eb082620ba1a1c2e506851f0e3fd89448d0b0b843424407880e26aa36bc72505721c7c23889a48cc70b8416c461b934612cc5fc82e706ba0cea300c9271345179e4d085cf110e098a2cdc9ad1136319a2b8c4f509e226ac3fd8cde8aa715c4346852688db1e04236454581ea03b43a44529818e00cc0cc446d8c762992232c9a10afa222c39585af0a510f9e04580891626166a1c6c6b716dd0a7e3c88793186d097631881d5915624ac47e41bf94b21f0c4bf4185853620a2050c4b3096a02844d14129831a2e9a08bc9a3030605b208ac2b5022d02e615c871f05090126024811081530cd40c24075861a1f54158404f809e26b437f80c10df2173c2e985d5134214dc4cf8299106202a425386ff0ba626b42ea85370b9e2684027899f10621be4380807b191e267c14c89a1135a063c3ff855f00ea25dc0fb89a480eb1fdc5dd83790c3201d2054cc01191e26943fd855f12ee186c4d58d1d0dae057c452808904360de412e409383aa056c0de4075935618042a981610d9224ec41e8a490dae27ec04982e300e9013e25385130dfe174c4d685d50a6e267c2e789a104f609dc287850b04d6030437c8701031e02e408a85d3135a175429b807b1356267c2e789a10182013c0888123025206fc48b8b71124602a41c684e513c902a64d589ad0a6e337c2c98c670fde13d44d280a90bce0ba44f2846d07121194186848f030906fe2e989ad0baa14dc03d89ab0c3e267c2e789a101822ecc2e88b350b261fbc00089a50152179c186819e822b045414e899e822b26ac3fd829f0dd61f9427d89a5132e057c04e814503b226a4387811502be129c24789ad19be13d46ab85d6822b063c2a281bf133e063c14981f710de11e42e987010baa1be4683829f0cc60f9c3ca84a702be187c01e8a7105ce2cb408a81b702d631a208ac3410eee0f9c6ac81148cc7129c0af861f031e0a4c08a8b6901ea2a1c6ac81bc837f187c0fb84a702be26b41498d5b0cc610b408a8b6900ae357c0df853719ee31ec45480ed037902e64cf89ad0a6e26846b08cd11356229414e89ab135a157c0c780b903aa18645d940b98a8626b42af8373134226ac1c68d25135a358c1bc89d90a4a02e2120c9a5013a09026b0c9ad0a6e164c6b087ee81730b8c05c4d6389ea2eec20f8d6189f62a72027c61f0ba626b42ea8537133e173c4d080c1009e06fc5d985d1166a164c3f78001134a02a42f3830c976718042a98bb29abf24c433d4d5d8f2a1ddc6adc4ad007a1ec26acc1bf0d22115a6abc1490f09355627a87f6993f268415a8c9e903f207c04580fc847f0ae4395823e8b7f1e2c2df4d53896a12945324d51915624a447a4239847208da551c1c3033a22ac4948aa29a9b08043f74a4b92ea2e4452587ee9a970a544fc828a93330ae415d89989a230804358829c9a0f030437f828a9a0307dc67545098a1228045634729935a228439445498afa24dc2a44a4d910e2932283c2490a0d33b64b2855f1359141e2368506853b0a8414e4c7189ea207255dc1f7052a2aaa17ecabb05fa268a00fc01f00322e6c3fd8c710781313635b8c88941f180c50789a493670c3c2bb89b294070c5c62649c780ae15f44e381148917122c5e98401082e2ebc5d68a0317a904fe18b813e84cf282c13340b78c4602da558c3b51a01066600881988c6b005c68344498d7a18d2223c44708910a3e14789a8893f0c5c24f47f18fe22ac2645cced135105360fc814c962b322c4d446d38da626924a5c94b13592a4e31f8d1081270214049491d901e2a4a0c3c1871345096e48e825a93a310ec58a432f865e27423bac8010ee933c66788ba8925b100c4964b91972226b2659c01d00322c0a534c023003e2c0a0e6c61f039a1a023d1ccc50f45249e01e88e48b63222449385b0943f12d453249b1923e26c2403c04101f90fb648b88068587268416183ec8647150c1e241b988c629a40dc413d935a22ac50f83f907f60c8c4de899e815b) (q (ReplayFast.packedGroup 6 0x1b5e341868100ae1b5a0a1c9a51342027415a83390285304e0a4845c9647269415a8b23047930060108019052a199c04181f70f6902464d080bd056a02424ccc8ef053d20a62bd8999133e02f44144bfd934202f45974bf98b9e293251dc9a305ca12b451d4b378dfe2cda331c6a70e0a198a536c20103ee29b44d2436993520da41ad405980b2018c08c48af973626b241ec9a1017a14942ed4605861e181441e42a98f7231fc51088ae852f1064154829697b326ac2088d38942724ac66544d789ae0e9a441c9a10b9216a44f444239342220c2114035861a00d45094bc588022a943b24bb3804e3392569c99f0112104414a8ad294cf26b403d8a67171d2e9629b89ac9743144c5cc44e9811213a25b7c58d0fdd16762898a748a0b167428285b9072d247e28c82248ddb247c481890084971bb412589a4907734f441d8d3e90f3336c4d4887906c90486092804b0241066633b830d0fce00c40cc4b6986d20d9a5afc55f0b252d3e646830e8e4727e43914b2191d62d9a58dc1830ab12c4e4a889b894f322ac6474a4b8c8e1e4c53c47ff807a12b4204831f0f610f163ff87fb14960f12587c18f0bbd2b965e087d713252b5e60f8c468b2f13d46aa85970bd92ac614987ea9557221c572473792ee1ab4455860b0e6d2a8e01580451035037e06f89a494970f2c4d54a49934a0254631823c943f0c5c64548778c8a24ac48044cd89f61332240c795096a12043744433967626844cf8a77086521ce43988771442339a50ec15b1a05276649b8ba093ab2a9439841a5925619140d249a7997e26a24c9cbc917b90ce619c89a492d315cc1f18c5a928313c46754927827a263a490c71f134d22f61928b56903f26ac2f9886f103d0efe4ae889b077d02d64d48021004602d20dfc0ff0f6206fa45dc8ab1325223e15582b7136d21c60bd8bcf111d07c60f8885d8d22268a41bc1f710530a5414348119342109460a47a581fe29645fc476792621e2c47c4715983a30ca373c7811a310cae484832a8847268439584228d5324c435443c9883a0f241e246638e2a1c0a191c387064502d621080b48c6b1e4c40e42df818619dc29682df1375183643688670b41172e20889ab08261fec42f45ad921616b22a6c429136d13364bb8a9c887f0be451143fb85f225021dfc4fb0fed0cae69384b506550ed652589ac875312d425688fc871b24ac67c4139827203ea195cc65065506060b48180870b13d45af434386ba0d0a195c4b51a4e0cf213fc77f015909f63c5898281bb26b435e8b1a81b726b435f8bc6804f009c4d64097848a1532013c0270186267a013c02701ba036c3ea809711622c6c35e86bf1726038206ec097100a037404b88050182220c5878097100a1b9a06ec9a101ba1b9a13cc6871aa109d64d1815f00b9025e0138097087210ec33b899e812f025c4d686bf0d7a2e4c01388b101c1037635f86bd004e034c3ea8b9301b909a60ae8bd883cf108445d40b593520c544ea4097812e032c4cf4097812e02d20d6c15b08b5037645880e0816b268405e899e814b1e2c6a84097935a267c01388b1018e030c3ea80b51352264c0138571099a353c458827f04f209d40608269080e1fec4f1807b19fa1f943758d8f134a340404b80e5144a106410e87b50f2a10fc2228249077e1dc204bc7650802002c5fd8c07107e33140638027018622c420387e5182230744d286031866218468084fb1b3e1f54695827f04fa09e413a8269035a2eb46788c1309b61a7406e843f014a11144148557069a1dc40bb809681bb2ca4134827904fa009c45880c701861f543f289a51a0206b45d682dd0c0630445fd8cc51b7a377c05e8b391556087428c80dd0112038c4bf8b4f1a2a1e5417e88ff019a1d9c45e88110f4a36bc69f81e6835b0b7453888cb035a12cc399879501c10b764d1815f18bd02d63c580b4844f26ac2a183a881c31914033c92b11e9009e01389a1017a267a013c0e10f2a26b401383171156019c49588fe80cf019c64e899e80cf038401383130cee267a013c9a9135a03843ca80c107f6221c69684e110ba2e6c2098027016a14b4033860c816b192c6a840279352221c06080e10f2a0fec4d6885d08261384406802704fa09e413483730abe26a42bc8ae5154614f41138d2d1356160c1b98d2d13560bac2708b9b15ca262c1c68ca9134a267c41b8923148602d2113c37318c220dc55840b5870a2872058c9a90afa2ff2013c0e107f6009a055c4f519bd009e0708795016226a405587ff004e267a055c4e11789009e05889a9018202f44d0888705ba104c05e89a1018609e419589ab135a02c44d480e1004e1e5413e8269011213c444882e3061a0dcc1ea8157174a089c55180ab016a268c543803713390cae070879501822ab44d640b18c8a21c44cf8635135603842e5832b04f209a433b87a10c6a26ac4d686b101c2172c1da887d11121e54060866301621c2456d40b1865619dc5f480e9016121c64d080bd133d1e860448b768cc722ac3588c570a7e21c4490463581c21e540608aad1359172e3e089ac876b0384013879501821f6442e81090ffe104c4cf80bd018626841da846d0f2a04244d587d9135a2a3c5ff43b5935a189c40680b1076a1f02058c9a3018626ac013827d04f209a41958a9b094e01d45f480b101c600dc56b45838e12) (ReplayFast.packedGroup 6 0x26ac208831705be12b401e851905d60d1a32cc07b13562684508865913451b3618b89a3095a3304353ca5900c228ec5a8465f8ef2260a32dc9a3053222ac0278cc50fba24c43df864905b9181e16f85d985322c3a16fcc3b0eca10045d68cf118d60fcc62382df167e0acc0cd8832828322ac0a045cb988e0fca26fcad707e512de31884228283050420387fb1719108e488842282832a9425b8ac7134a1ab46078c3b052a050405e87650802316c1f98c4714562b942ac854f17b22e6c59844b78282013c6628191154a137c3b28401187614240c7819b18c22cfc57284b707e5137e4888422896f0b7c62344238f0223da0a0c141154a2ea20a0c14118762ebc20b8401009e33146358c0907e6311c25b8509017a0ad441986490f81076e6048ade828305044d1803d150d05060278141198905362158142828319143e0404f809e05044d1803d150d05060a0814d09be30ec4d68645014905360278baf082e10046358aa51751013e0278401154a1d92027c1410016013c5fd814d160e137c4308c3b03ba302421189ac809f301c41f84df10c230ec60f804f154a33c45d680cb03ba196438889aa809f30ec0ee89ad0c0e26b414a804f135a0a5459d8b390b9e221c05e85cb154a1d946788ae5175a2b9c0c789ab1a5a2f0c6ae891714e1013e23e876519e2345c5728bad033600f4256804f1652076c0f9888713c2009c2e58659135634b46ae815f0bb1181e552863b0d6e33c45d6827d0ece22dc45c865b166a32222ecc9170379130e23e876488472a943b28d1714222ca40ed42df9812108a0a6c14d09be0b7c61d4423980a1e7216fc711080d053614a8bfb028231ac63081f70986053421180bd0c620b7c58d8bad154a33c2211c14d03ee0a544d08b3908fa1d946788ae5175a15f4159818305160304211878b0fa226b216fcae51262105c3b28bad08fa2cec3958c6d0caa1e2c47c414d83ee0a5428489a1167211f43b28cf115ca2eb4395857d17a2224c06080c7018626b444188870bd21f5435685cb0d9a05345c78677135600043fe82de89871b943978b3b08fa1d9468b8401001620fc4208c0718222fec38f86a7165220d44d741dd934a3044301871483ab2ce423e8b2919e21cc46028607098505060a08417080217640a084170802002c32f81d503ba268c39781d503ba26a40138141082e100459d847d19e231ac60488610f3a28ac6028c0f07762cfa32fcbfb180e20fc4308c1f154a33c22ecc9a518222c1c3018861186630746048aa519e112de4d28c0f0dca1c52219c123010a041a1ccc7090d4e24842db85d10d6e25dc59a88b30fdd07760ea80270d4e196453389aa83af0b9c3b841d58282105c2008c3b09be31ac5528cf083030be45504141935217645d68baf053205043ca8317062606045d68baf03ba26b20c0cc3b09be2f146358c6113f6060461d84df0bb231844fd8c6b175a0a645d780bd16362b94552876483032ce423e876515ca060c159828b0cee12dc0c04141975e2a943b284010016075c21989ad03ae07545d6803d175e26a401380531356197c262804f189a26941598141175a013c02989ab1a222b6a0a0c9a100aa29fc1cc842b028110ce5728c09107e218456f8c1f0f3a2fec60286a7175e1c2464485cf08652c1e60889a50016180c42041dd98fe2c1c0ee89a518ee2fec0058c6318ee2fec3018c3316522a943b28d1703b631a46038c8c98c7318c43041dd83ba2a943b241dd95ca07746348bdd1652076a646cc11183931de552876515ca28440a24b07991a2c1c6348b3b18ee2cec23e8765080228ac0a28c0e98ef11f4430876518ed323663f8c0918d62b7c4304c7f88022a943b24c77880231ae0058c09107d31a635b83170f2a18ec390844d0cb62992583cbc10916002c604883f10c22b7c60f879d17f63014397843295cf19645d641d583ae2a943b28401175a2ebc31d89ad03aa075c5d68027154a1d94200800b15ce075c53f89ac95cf2fec3018c07107e21846198c1d1822196438889aa83ab26946078c610d6e21845158d170e3e2ca40ed844d0cb6075253fc9a9175e28440a240938966024a53bc8ab160d28ae6048c1d145520d62e781db93422cec53b81f283af2a943b2840100162eb45d789a90bb230ec26f8c61107e301c6048bfb15ca180c4208c1118d2060c0fb829905660a2c0618153018220d4287850b135a1ab43ea81810cee075c4718c671355075e342863714e20b8427389ab03b6075c53f8ae698d326b45d78a270e6d319e1c483fa98b702f463082b51065176618c8aa518ce2a943b2840100160c6462d800d187614a436e8bc113422ce45e48d17181220fc4308c1f0f3a2b7c5fd8c050bb21a9c2e78709191117665d7873116521762633c4df0eca1004005800d107e30245d4852915c9318e603883e98c3303c4d2800b108220fc3728bfb180d316e3b28401001600345d68cf1181220fc430879d0a522cfc602494b89ea252a513c8ab1695281e5c989008c7f281c0f181e51961152631f87250a91198633089a282970b9c0a5834093cb289c4f287d493cf24dc4f34c57894a3502118c231061d1dbe5cd87f50ede342a4f2c2eb16ad1ede48287b6826704cc31443cb93560f2c4f24c159346320c544830c8fc724dc3f14075832601d2493c405124d0eee4d080550775))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c2bb861903d213b42b88ab30d7e237408f41e9807a096c463829503ee1c5c14b840b081e07a21a0c9a3150e00f2180c18f05260a32169c18f1561020604d838b0101036606c89a3133e0a640c782dc84a7025427b825304790a9e27a895b0f2e33843c240d9933e036420442639b26369452a8da31b62141206cc0d9065a144c0658529052a177a06cc4a501b21e7c4d589ad0a260cb401387fb054e14a467288ab0936127468981f709822e344cf82630546258c38b8c01086e0aac273892307fe0b9c62042a78812267a12dc35d042f0b9c1a040d9887210ec06c82170722096c3ea426395a20d3c423425b933e0a5456a4217860226b43cf89ab065a144c21c843b01b21fec45887670a52339421b82171096219c436899f108e255402b892b0c6207dc2c489bf050224144c4800916261fb210bc217052a267a10bc5130f3e26ac45884390876036419687670a52085c0fb8301135a1294146851b0bbe0adc31682a70a2610e421d80d9065a1d9c294898d12560c0428d85df0c5a173c0fb828d056e1fa43cf89ab1162085c672843706d6022c4d687fb094a1654169899f0eca096c2898439087603641968ce5086e00ca12dc4e300ae149c4df82630d1e22241a689ab04b61f2c2fe434d8e2e110419e42a7889a15c4153899f07fa0d3210bc21700f6177a3b3c99f08110ff668989ac85a70bcc49f82d28603144c21c843b01b21d9c210832d086e0ff440887d5072203c44cf42d386020b4c411479f89ae267a3b3c4211342027402887e08ecb1c9431687cc85030ae439282808eaf068c542474f90de10244174105933e0a5408241ed83da091a024c9a1024a0122398c68711fd160e2c18bdd130228144ea472f807225fa1a6cc01052a0d3238bcc01052a06141a6cd01069a1464173897f0072102a384c91104b91c0e6228b0311b11a264bb8b6e899f22b41f884cf0c061a22372c40512291b365ee8a9f08f9161e2c383b48647108400e82f706450da64d482f706d11b1e2788bb081ab2d8406a8b2c8c871dc422a84590439015602a867a86e3190c4e5436d86ce0dc4333436786ce0db234ec7cb14b91a2660788d88cb710b421287d88bdf26dc5e785ee8cb3118c50a845e816326842e780b088fb11f45ee8981140a2ee22e5c4c3179226045728baf177116b62ce8a990fae2eba26fc83909bd002e00585ad107e2b7c2e541f3898607ca329ccff1685189e67f8b628c1333fc44046078d8e33a2302c69d10e517ee34e8ce8899f30c4267448b8916301a2e3c48b181110062008c068b5b1004604400b8802002a17ec2fd0ead167617e8c048b072a943a7452b954a1d9223ec47d0e9d05de0bb88708a53144c4cd8ce487cf06741f345078b8e26ca26dc62d0e2e1c1c38144d7865a167225bc7fb13990f1640283c487f70e1c49343f393c626b204bc09713490a961528582879b257c4184389914216b21c0c4e70a0d045608a89a08633080468342df863214a2050c4a5014108663e189ac803f201400f41db89f626d20eaca771359050661189ac805f034c19281a3005d03164588d4c816302c44d0408d8b9e1ac429f808d0b620e02046c9b910d2163a01ac7810c4d001e00389a502822ce423e8765080231846078035009e33143c08688806b2ebc5d48a2b0836136c5ae81d512322f02003c1411342013c66288ab0f020314003804f198a1e04455808d13460a640ed808d13460a6401e80350822001c0c784ad0dc62bf436689a3095a063c01e804f198a032c013817503ee022410c88e519720e2426b41db8dd21eac0ed80c10196033430a880f16c9076e3c080e10bbe19243e040c59352194c38486450c621904323879f0cb6157c417408d809e33143c08688806b001c0278cc50f0222ac0a08b3908fa26844d587fb10d620bc0668035081226ac43587810ff6033401e82990dca1e9c37488770fb900d64d184b71422181a003c04f198a1e0445581411342001c45581411342013c662849709221cbc4d5852b1736203440781e100ee194c1fd808d0d660dcc0d7804f198a05044d0872f135614ac03b880f101a2e6c2488497140222ac59c847d0eca10041fd86770cb20b7c01a8c3b17822f2468b8c6b07e6311c0ed86050c123052046c55f06d62a3c64e830c800f12dc37489a30f461e9c3d5803d05321c2404687810dd21eac39887810dd21ebc52584b7193a240c3d5890d134612e41fc80c50002001c32087c0800f157c41783f50a1a144461b8bcb14e60c3c4d585eb10ca0dbc1758953128e221c444887d0bf626e41e68007135103160658411193a268c14c803d05d62edc1ae87a5031a0312398c82f101a203c5b2408d9356257c3fd88d707d603340464709935224c43e746e5811a30a2329ccc50f0226a42df857d110e24c43d187c88a57013c662814113421cbc248849708fe12242898781115620bc3d68a4b0a56013c66287810002194c33b86891939194e0278cc50f02144c0a089a1105e1e7c39789ab0822124423f8a0111562ce423e865918760b7c01e829914b21c242f5865302b61b9449587ce8a572f2c2f586c50ca6058407387310c8214aa398c9ab05d6104461c8a7313521f642168831051e021448f83268e5f144c6688bcc89bf20fc26f47098eca10043568207160e2f041f98bc9188e345c0ed46e58a9e) (q (ReplayFast.packedGroup 6 0x148c2168cbc88e31e2c4214093853200f404943ab9356268c01e83aa88bf268c4a181ba8397309c1258c2482e7072c0e78172889b006400d876888972afc3cc808c88832f945814427807a104417583e514362faa20dc55f10b50ffe456828c85530aa468f43fd97921b3214bcc11052e26921f7c31506c603d21f4c42d110e28ba1f3c7b90c4d0efe31d8cf4854f2fcc153408d999a02321ddc9290e610a5e54c829687232a64456408d8c0e02321c5c5370fc90dc603b806a86d30c7c201891286cf0d945be434f89f619ac387403b89a209ac01d434d9162192424a88f48697268c186819315110d0625a84a70dd10c063fd894c85a72694608860308e90a9e55f8364854b180c5ad429798320a3630183f0842f129410b428785d60d1a13dc7b31a5634c213bc119163e047213ac9290eb909c63ca842d07de2162135c79508260fa442d4253999a17ea02ac05700a908a64d2851904a62aca10fc6e51355083e66784dc840b25dc2cc41e98a5a07b20ecc411079906ce1c5834a832b0a2c500828682e71d8c1b289a8826f0c9c28c80f4820b160c5728bae81eb102439740d99782172a046cabf0ca6288467140819342109c597406b85be0c32028c08d140209ac252806b04ea0234500802701020c5c0358a8506c6007400d8019094a01444d58cd119ee09ec13b826b0a16143c06c80530c5a267c114803918821dc42e787250826103c1708479020a1f5418683d502ae187c2bf8057143224ac25d86d7179e17bc348813680d7267c04689ad00a226ac6688cf701020c5c252827b04ee09ac500802703ae300416e806b0cce0c9c62c80530ae201f437b86b712c2187c0b2857f00ae11c44238577061a00042ca4081935a03d44cf808d135a01444d58cd119ee03644358b370ae209ec1358a01094e057c454808100ba076401b82290e4a18b40de85cf105e11340f787d90cae149c54985e307ce188a040c08d00a226ac6688cf7135a03644358b370ae2236c4cf827b19f6337c13b850b0a1e009c33382f716d20204242848f0faa2cac2e7826281eb344c4d1408182be129c15385d680a3023413d8277004e0144131808100a2268404e808d04f62804013843b124603d418b84a5133e075c64f408181022a6a07ac195011a2804135827b00a2268404e8277004e11c402581e914ce10ec4918543044226b407a808d140209ec02889a10856027401381950876248c4d6899f193e0bdc0b983c509e505ce0468a0104f610ec491802700a2268404e89ad04ee09ac0ca81e90c5a267c64f82e90442049c08d8399054a142c28783790b3627ac0b981610146198454e869109ee2bdc52f84bb08ce087a0b9c17309ee0efc102417382e608f207ac9a3094e05540d9899f1342027464f820f01ea03b417483ad09e5083e4d0809d193e0ba42a2417388ba117c0b98a5e840b297c22e41e99a1a2dda0cac051011a09dc013847100ae0eec13186c3135a09ec50086f70dfa1aac18687d507aa187c495867a80a30144046827b004e07a404689ad0b9e09ec1358195040a1ac457a42058f42267a0f4c0811535065664e899e80a3267c046827b032a009c198875704d613c41348a4705ee001406c85cf135a2804285850f09d20de454480890f6a090c028800d05bd0146392862d108e015c02880250a4e2c5c52e83af0bce07a404484bb150603f20f4cb0506d20d9a0cac99f011a26b45008a111511023601380d903d206541008203141608143f389ad14ce26ac54d82630b9e28444d188ab011a083a131c9a100a211c2046c7810b621ac43228adb0dda1c14385808c841f0f944cf419583d226b4358828d004e07a413182710876065432281a112560f5430f80a306e626b435882970d62009c508839913421fac1078b23077e2bc214bc9a311560a4c1698d2313422de440e86cb0cdd0a3653389aa84e326b43588a671356020454d426384e207a44d68263133d09c60d18a89133d098e008800d078628444d041e9933e101c4cf89ad0682344c0f44229934210ac5fe41e9933e0a544d681f7004e0c5c2528297094a0c5c06c89ad0ff6267c600829503ee009c2e78229004e267c14a8a5701b226b41a0862d0e4a154c2e78bfb0a5610045728c1f107220fc3018c030fae2f040f48bad13aa22b4617841b198a1814252831706ca1fec0fb8d4f0d7e1af435b8abd1822336c46c8a091986334c6668cab19c6189c13181a1034609c4146899f052a07dc17382e115c201f462c8a4517262892146c77106c60d743338c5912c201f430f830d00021654495837084c7129418b87fb052a295c0fb828d115624ac15582b70fa6193c4428301094a0c5c27a84e709e213b45c88ddf1a2a2acc6958d1f0ee234d4698844b08aa351c6a18dad1b1e2e2427785c11b3e2cf444b826286031c5c5c98a24845315c468085190ee20b9c170840b18821d5c01c8413081e106423c81050faa0c3457083d501460a341148628852f2684215809d056a2ff4110812700d6139c27685710d6e075c0cb8c5909f203c40768ab483af0d740eb406b98020a540fb8d0100d614640eb4105933e0a540fb807d020a1ed401f8c55143107a6013899f052a295c06c89ad068218b40fb818f094e231c14e82d3060226ac4d082b905560adc18b892b03d20a744d587fb179907a653886910cfe) (ReplayFast.packedGroup 6 0x26940fb84bc84cb367c6c78c5106fe11cc5758db51b26363c6cf84730625081e49b861d0ae5081649b82ec830722840c141d9934a17c40ec81c3020907664d289d90be207820cccdb50601061e1c3851306d103a649888a10f16242c2c44093812603a41ff8a8b05f9060e485863111f905d64d48c6f134105a635d858d020b1d64082411785260eda082c537126e0812074c28d0125037e4d5840307ea0fe430340b78c3a24dc2be872b0ae502d629b82648127303c60c89a507e22b74267406d8a56041200fc9ad1156045c4d6801f0ff6257c1b880df056602d414c8183053e153c0fb87ed112a081c18c84fb017a030c0ba80cd02122684209803d012603a40368a4902d202da074c4b30a322fac4bf82e70aae245c0aa81bc816f0be433b401f935a22ac1b880df0a0a061c04880b51356109c1598299030626b403b809503320a2c06381d91736007c05b8a4309f213dc206841501d232d20ecc19901be0dc44d580b5084e061c0488781056626b4148814102d213ec4bb806c8333037c0c389ab06e202d4213809100ee1e044d6820305220664407880d16c9061e4d688ab022e0dc405a89ab084e1e0406f8299030626b41ce80bd018e030c06089a1169a0764407880d016e0de40c38b6486f333545cd80c1084e28e42a182f705d20de41e283c909ca13ac21684290b1e2dc420981bb01c60eb20ecc0df06e2045c1ce80c1016a26ac21389ad017a26845a680c3018e1e0414c818302822a041d787d909f62c4466a81d902d2080c15883ed112107663c0818303662a6c53d87bb122e076205bc80d101e1e0448884ff058202dc480439d816a141406f8183056620ca0ccc6c303310dc605a8299030626b44d488ab080e1fec2a78c9b040d0c4e6d1830083b3056c189415383c21f0208bc0df0a0a02d40c1815281bf045c05a89ad115626940a289ab084e1e044bb8141101a203c3568bbd0fee13d41e58299030600f420881d908be01fc06f84ff0faa0dac251429193560214540829114850c4e68186e885232a340d94117935226941488116860317f45fa4117935a12dc05a803d135a25dc45586ad135610443fb8bbd09ea251c29d839d0966024c1438079022e19942a24291935226b44d286ad016a0a640c188ab12ee05143fb8bbd09ea12cc1d589ad115625dc0a0880d101e24a43ca80b50a0a23fc2a282c1092e19744f88579134108a664e8ac8816b14144d180b51162101c148829f03ee08a449588fe852326b4203895f016a22c420f89a4845312444ed414592be1ab44bb830081a30ba444840b586e2268c4d68505016a22ac20387fb0a9e12dc0a08201134a13ec1598b5308c205145e68313098a142c287849708fe075c26e89ad0ff612dc4d28145179a22ac2a782010a0a0acc5a9829f07d605042a88c9b1872151c10387f90ef60a441a280d1045113766458c9288c30dc420389ad0a0a12dc4d282b30ff626a464d8832862726b4455829f134624ac47f40b7901a203c5ff81af016d037e4d6880f101a0b045cd89ab05be10441758313062e129411280df134a051403b8bff0ad215dc2e682c8862726b44d588ab06260dcc5a5855e844b0d8c11240df935a22ac35689770e522eec26e40d181be03442304547910e195c4558759118a151c61c460b8a2623fa2a2c4a30c1624a40ce863d140d05464d689790a8902d64d688ab0a0a0dc44d18687016a05444d2829f03ee2f4449588fe8d0f14144d189ad1352101c4af87fb0a9e225410089a517a21a1a0a8c9ad0d5a153a05ac31505be10244d689ab0d260bac1c384d704de344c690831307de02d41938151083e128c27a863d0f26181c532415182a226944fd891a8d0f132c2a886868d2726ac1c38a428a8b15144d6448189020cea343c687126223fa2a2c80502810dc64d688ab080e066c4d1829f125623fa189c9ad1a4226a4189854506e201fc4d281d90d5a2a422a3cbcb0a8d1a264d6880511560ed233fc5b9072d19e639589e88cdf119c1ca45798c162dd45398578824310ac04e81208cd7040c5b98b088ab302f42ac45798af20b2223ec47d0b0519866de875e8ca7268c64e803d0966194a32bc5cd11bd194e06080c30cee217c2ab82e1127502de33c80b68c530d7c20783468c4f21b438989668c471e5447f46079216244425a8d0a8103268405f808087db0fb44d1447d953e264a0b9cd3102e60dd20f9c47d153e07ca2fecb3d113d17ee69b8d488bc734d444645cb9a6a35222e0cddf0ec116e66ef85b88b7b18bc41445458aae151223ac9f308e90e2e1c589ac8b4b1a244d645878b0e26b20bbc17902ed128e39b89ac8127060c049436d96d20db2191c02306450a6e285829a879f142c25140b5816a26a2198c3310ead08e611c89a485fb167417e43138626319a16fc00d05bd0a9e15383ce8b3b160c2ce43ed85d20fb20f9c1f317b9166e2e18884850f12cc143427584ea26a22ccc2eb11791516633806a8a3726a43e38a5b0a4514164d6899f0d62299c20344a3894613ac20a818489bb23544ce44418d461a94220443d956625fa1f6c445087a0fb224ec421062a302a24dc92b0b79112e377883b0895123e32285a488971a4c34c431b8636123a1e7ccd913522fcc22543c1812a0f3c1e0448f807a12cc1708c98816b0bdc05a44858f2a1de41f244758a7a))) (q (ReplayFast.packedGroup 6 0x26a434489ad07f2007c4d1863113521e2c4988007134202f44d684a5080e257c3fd8843097a344c45589cd0b4e0c4c28287ed134a08042d084fb056a027419c8195130e1a0402b857b108e044461b80f70002125c24c8d2e80db05cc0e78262800f26b445585cb135a101c3fd8bcd000e01b401e829905520a7c3a780a7053e24ac47f40a7993a24ac5b288f50002192433b853a812b0cac22c892b164e1924530406d934622ac14f892b11fd001e2e583650d1234ac4d68c3b000e007c18b84a5012a1fec5e68999105e075c3a7886d10ce01b44d689990ff620bc433886d0e9e2f34252801f05d6109c40a8a031346292c455855080db34540368299007a063c4dd8bab05de17f445589990aa2283432e8a4a80db2f044cc87fb105e11f4036886710da2f346628d4f13462eb43eb89d5099e311c30288ab0c621f5c66289990ff6257c44a8297011a24ac00485870626283427585a11b1e24bc218871d137e154c63685770396336c2a889df14a20bbc5c483751596099204ac4a50b9626ac20886c30c0e26ac1758411094a172c4d6801f0c62178c04a87810f2223bc5e583cb094a16642088317135a01dc4f28bff0b0e170c27985c6812b007c4d68415003e18c42e589ab0d860f3c1758411094a0c5c4d6807715c2128c68988ab0b6e145c24f8599140627941af8a9b13f6292c491855f073a050404283a5012a13ec447823d014e093c287813e8c0f268c64e8bf1053200f40c7867702b603fa2fecc9d0cee1e922a8c63113321fec2a8895f0fda15a441588c3118a00241898b9e8bc7292c5478a028b9726b44d4878b1556221c20387fb0aa2269c1ab45c7879a02144ee411b813a046a102c9a9110e15f44d38acf0eaa29cc10240ff90360c5c35380fe8b8716dc2af8cde8b830c9420884330a5a01fc0838125036630822d6c9fb185515e617782ac840b26a429e82050421037601e84b303ae0b9c06e4237817a0482053cb53014e08da090c2b5024115963c583768a7703fc52c861a86fb04941be42639a5634544d589df0b96098c1bf437d80720d8c1be443f8a5a1cca201c16117e105364d080bd029a26820b9cd15011a294468a89ab13be172c0b9864e878b01b45e08aed08050bd63bb807706d6159402087a917d2193423c8d1b061a0bd41e2441b9352229449b877719da157c20d865b0f3615e2101c9ad0856027415a80bd0a76344c4d1829904061f0451386490c82157c145814113f613ec21f4203856a01dc36182028a0726bc58685d30baa0f4a20ac9a50d5a24ac45589770b5a17c45488141082a1b244068b97169d100e2018a8b0a050bf64d088871891074e0ef81d3039e1cac17e45b98a1226821bbc0bd018234a44d0427b86ee09ec2fd45ad934a1cac56145a7935a1fec63e44a98a260fea101c0bd156e080c254435794e60d5a2cec9a5056a027411b45938326248a001cd151356336c6628a5106ea34c461a800317c5163e57085de893722ac24d426788aa099a251c4a30c6224ac5cb44158c82191c20a4589935a067435a881c8b0f24ac31889ad0b6e25744858a0d140e1ad431a4583934a07dc34f4579938e11d2004c96f001115a64d68bcb103911f623e85c68acf0ff42e3430192560c022abccdb1a5633144d2860318220fc43108d2b15d63414001c0031191151e17584b318ca23ea069c2b501a5151617c89fa872f367c1cb40af8856269404e82b50f2214ec2db8bcb172631c4676836f14460be44fd830d153a028c057845c8a7722ac4d644ff91562034407885316c90fe64558990872f13f4451853b072e16e42a28a3f0a8d0aa61fc89ac841f083c15444dd89ba2fb427f452b98a217f42954549915626b2295c53b0a8a19fa282c9ad115625bc3f644d98e3628cc3e941f389b207cc14b8c3b0a090bf64e483530c221b6a049cbfb01260bf21b8c0cb0ca506be4d681af06e104160e181c7020911f6295847d00d90ff606c84c307f9151e6db86608a8b36d4330453b9b7a170227fc6090bc513ae2e185e289cb334c44244dd8c122212267ca990f3911ce403899e812711cc049439d873a31021d6c3ad13590c4e18989ac81b7036c4d644cb8cf226820bbc17d02ed12f6487862688e707cc2d64461935a253c4b587ec88bf26a4498857d11161d4c2b387950cf9113619c832686430c84496444b8d161a3c34e43f99006132a0f9c1f300d9034e06989a080c326b445583f880b7018402d43d19a560f444ef444191421b9a21ac9ad0fde298c2f641178a26045a0a8c9ad07a6054220acb5f135910364d68a2712ee1f0445586410abe0502201c59d18310ffe1c08b3887f326b43e086410c8e161a1f6c6410cd10fae4d285a70dc21b4a1ecc3d106ed092e12586f0879726943958a128793269415981f7132d08e630f8238876f055c0fe882480b7016c0dd42659a6209921d7caa717090bf65fd8bad0b06300c4d182fd09b20fc45668bfb099e0fc4507844084c734c4226837481a7034c13143ad8fea2e421d5c9a50d6e269438f8208873b129418b82e706ba0d12039c073064d0e063248645196d0de61ec838086e3071435c859286d305ac4fb431392a23242180c1e1172d0376135833a81b722ac06d80e101ba2e4a0e5c64f089610d2001cbfb147a303438181cb15d2000a176c54906ad0a4649b8c80851b) (q (ReplayFast.packedGroup 6 0x7844ba82790f1e0fb435985970edd01fe4d68513055232b4400872c80b7268c01b84050532032c1a087bf0c92016c02e8aa3020e055403f8c2c81ab1bcc1b28374814f0a6459082dc80d3015c5994043935a029c4d286ad0086169c4d54043800e01a405389a50086135c20640b9916e22e42398a7c814f26b405c89ab0ff6029c05c8cf71355029e00380a7174e192406585d9135a1f0402140b980d204340034043935a01a400380cb0812010c053803d000e10244d68069017203545cd854719ee26aa05cc007014e2e9c0948189086e02e2021c9a501ee2e6c07c89ab12be010a07cc007019601a424e40f7862a339206ac069000e0c542048bb28173001c0658069062a10246724069935226b408980690c8a02e43bc80d5135603dc32f848f116e22e4481890d135a1ab45c7886b0ff62cd44b6866317ed03de03481131352029c05c89ad031e24c438f86ad0532140c16e40d5803e01a432289ad02261c7c356800701aa0fec50940b980d2044c05c8711135502e64d480690f1626b432280b91aa101a607b811300d2103432389ad0c82157c00380cb137a23c459840f7822603dc4d589ad0d5a169a07bc0f7135a044c356801f000e0fec50980a700d2001c0658113057229ac206407183de01c207bc9a9003e26b44d080d5000e032c05382990c92177c0ec40d5822626a44d0801f13b101a6089806901ee26b44d483f901aa001a07bc0a7053203e407b86310c920b7207bc9ad0226007c4d0872b000e26ac4af89a1135626a43fd888701ed03e64d48069135a029c05c8991046622c431b40b9814e00f40038409063e2bfa034c9ad014e00f4003840902261ab44d489310532032c5bf897913560c6c259848506420bac19d857501f21e1c21983eb149e01a44d489311572044c05380070532032c05c8b6706de0542034c13f05a218c432489bd06a6294c57e800500d21b0209fc113135a25e400f86ad07d626a45bf89ab014e24c42428575059a1b541a940f99352268423280f908be17d44694113934a07dc4d68007019626a43c589bd134a029c14c813f1352044c00f8931000e032c4de878b016104fe3f4818f1aa1044e00380cb014e26a44d689a5137a1e2c2ec8d5081ef26a42be89310f1603dc60d411183ae04da053c0a7022226b400380cb093a12dc4d54111800e029c4d2810d135615244d1892b0c62032c204831519ca01ec14f81f711ea266c5cc410d827a29d206bcae1016502de2578360814f268c06b89a313521e2c05b80a681af26a43c589ad126218c445588f4816f26a400f80b71342001c4d688ab0d5a061c2a789aa814f26940fb810d135226b41fc810d0222001c4d285490196029c21680d7110e26a206bc9a101ae05340a140a78222001c4d28549135224c408981730222152409f89a9003e001c49889a50226268c31888c50d522a5c15c80a682e7268406b83db029b13ec09f40d78726266c5c680d6827f26b43fd814082272b3c3e289a100ae109408a4111935626944d189ad022226b44d18d211351044600383fb1342032c4d48887003e16dc56782fb02220a04102411180ee0e1c24c8495124a2b82086c007134a26a40658c5d1342109404e89c704e903fe0fb8ba081f325e435685af03a503de4d0857d05fa213412c40d5935a22ac0c38555083d02be204831f00c9029e00380cb106d0216196852880cb144c4cd8912800f26b40038645115624ac0328027010a0e6425b89a313560ea40538411134600f414c818f01aa03fa053c8bb084d021600389ad010a26ac35885a6810b001c03289ad010a22ec0538007135a22ac04280e10f2a06945a588bb00ca24ac508838905d626845ab8689015d029e21389a2810b26940328051000d01964d680070c8a26a405280a7000e26b435885a7134a007c0038645135a26a4052892b0f16354c03280b10d6226ac07b801f000e19144d688ab135216fc487892b0f160efc4d582eb1a2625640528d5300ca02c4358853f010a17442af89af09b615ec393858113720d2418187c8810b26ac2cc89a500ee1f5420880bd11562594279874908ba021408689dd01f2125c24c831d1a65043620884a5134a2bfc2cc831d0a5a27ec051859c81ef19144d480a5134601dc691818f007a0a6420880bd0f16354c45585bf193a14b457f82f50835034e4d289a1029a034c2a28b00814f26b40038399134600f45434065800e26b42db84031525001e34489ad000e268405e8065014e0a6436e80f7115624ac0868427040610344d2410d93561fec4e685a7053e269410088f5056a192414540f7814e019400389a1135a22ac495810d1356257c3fd80f6821b063c18b803d053202f42088427050e10cc58680d50a31029e4d689a3014e101c455892b053e23fa053c9a3000e2684032842b135a0c5c25284070ff6344c45589cd0b4e075c0a089a5040213ec5fe80910899019634489ad13520fe40538007134226b4032895f0ff622ac07bc54f112a080461589a480cb26b445589ab014e00f420889a9000e268414c80f7193a02f40c780d50b820a1c21986e300ca0c9c0b58aff0fb612cc3c5893111a611ec29082db0d8a0c345a2811300ae043455b847509f614e207bc9ab05d6063c2598299003e24c405e89ad0c62344c4558b190b32125c18e85ad050a128415c8208814f) (ReplayFast.packedGroup 6 0xe6c1e041e1935a219c43685b4815b025442580ad13521e2c04a40ad935a072c3fd81cb135a22840d6895b000e1f5c4d18bd517a621144d280ad0e9a057c55d84d3053a0ab2056c1cb108a269404a8795135a22840d6895b000e1f5c4d1803d081202b43eb89a317aa2f4c010835d0376134c2bc89ce815b232c581409583a61f5c4d1829303c226b40e980ad012a102445086e91a4e1f5c4d184b9039606b4003829317a629a465983150ff61ec43998845010631644d241e18fae26a44988a610c920b7204ac1d3135a2284374890703961f5c4d1829317aa2f4c34d86a10ff62e040f0886f10ce15b41198095135107860e581d3176a26944d687fb0fae268c450882f019a26841c0892b11e9076645589ac83a71f5c4d1818f05260b720e5c99f135629a46598089039613c41134009926a00220e5c1cb135506360c689ac839f022400389a30526320c278809916b20d2a0e5c8af000e1f5c4d189ad14f20a720ddc34305ca0d74240418d840207dc0c68434836b10241868ac900661ec20d6c9ad040207dc375818d92ee26920a0c4b5122205020c4c8051359061e14a8651056603e442c40d181a226aa0b9c317135105b64bb816c82e30a542ac416d8b1a17b20adc41d0a9905564d6897702a71fbc083849282a306443168282829f17fc102414d934a0a442de858c828f24dc4d0857d0e4a179c3b241459386141a0a1c00719f62d9a0a0c31503ad04fe4d4893102e904e600382951346327416e8cfb031a0c6c186410d80b6057432c410b88e60eca083c9ad12ee2fba073c60317f630ec2848c471672039c15340f98182173c0ca40d7935a068407480f8814726b44d581a1000e07f40858ba10ff6256c1b9829511422ed455485eb134a13ec08680f901d226a418b810705062d4c06b8477090e028c0ab82670ee1035e0d089ad01f2005c00780e91352041c18b801301ad041e23f810682671fec5e64131935a1adc4bb87fb086904a66278204821726b44d5889b07e6068407c8373021504364d5886b021a2cdc2dc40a3800e07f40518abb19462092051c14f014625f2083c1a1135603e4083895b0ff622842f583730215041e00381a101f20c5c0fe89ab0ff6256c45087ed12ee26942f5810706e614244d0810d0876300448589230a320e74318892b0ee2104c50382ef022708bc336410d935619cc1178a4082171afc1c64107834222840fe83731742242c32286bf1256281a080c691072903e64d184ad0c0103de003899e81cf0ff45ad40df852a268c5b382dc81ab001c4d5821f053a0b8c4fc40d38b4231b2050c1f7112502660fe8b7680ff0cd419989f911c210dc03e809880f700dc09c40798106048c080406f9346129c165406d93460a8401e84ad0c022bf421f81b480c30ae438f819480bb032c1bb405b81ce04ca00fc3d1003d010e0d1802c803f2944695806c801721bc2048478800f001c0218513135a22ac00589a512ee13fc0a0400b800e010c1fa801f1782001c0658043135a144c05087c10e12268c07b8baf082e0a6432086470c9222ec61d80611a5622ac49585110a1a03e4210805d12be0514154807f15b230440a9827f0efe080429a80010eea21ec6c7858b136227b427d8cdb05f61d6c45f890d056a0aac11580d300de367c6d78b39184a17e406c87150016311c43c807913460d04210832300b60f1c1d0839f064e11a40d640799a2a167c5948ac503e612ac15380d509d634c42fd84ef0a56037c61a405d800e010c28980a100c203e421089ad0e12268c14c87c10c9201ec455892b135610143c083411322041c00d805b006e0174551832905f20b8c0dd844300f20d62083c0070086144c28689ad1256028438480610f82192407c89ab080a1e042c589a30a220a645218323064e056c68181e303ca042c04485aa81f3010c0038513014226a44d688ab00c2264207bc3ff0acd028603d8007008626b4455892b0a2603dc18a8107053e335c30580a10c9203e44d14107800e03dc2048043135a22ac49589ab084e268c2db860b1726162404483cc81f3310c2228cba81ef001c02189ad1156144c4d480f712be0eb44c840f79352001c02189ad1156144c4d58991000e010c4d688ab0a260ed4404880b16ca041c24289a280f7001c02183f500f5037e31f8a1d146d01ee0038043135a22ac49585110a1a144c065807b0e12018445d87c1134619243238641053203dc21080df12be0aa403f8ad9195e1dfc1008535000221ec3a0834113da13ec17d875b077a026c11a82b113fa0c340188a8515fa2d040f383d7103d037e4d685130e12268c14c87c10c9222ac49589ab080a0c8c3c08a950b1612d41378a4301be016c19340f7800e010c4d688ab0a2601ec03089911351037e0ad856b0262340a03dc00700f60fbc0038043081226a407b8007008626b44d4851307f101ee0038409008626b4455892b0a221434289810d062a108434484ff028213ec06f829f00f607dc2c5860b11ea12d44d1864918860a6401e816d13da0cfc57e81710556051a06fc007008626b44558513144e24ac4d582eb01f216dc12e860b01be1e4427a8568821b001c2048043135a144c4d480f707f103e603b80f8820f16dc1dd40f9934608a41f240f7935a22ac4958513076a202440580f703c212d42ae40f7901622ac4048b650f2a)))) (q (q (ReplayFast.packedGroup 6 0x33ba066c7070c76173c2d887b717ce1daa05ac9a50c3a25dc2de89e7126e05a405a40bb8e4e1502057c9a10e4a2be204ac0e504390206003899e80ff26842be872b110615cc30b8c4e80d31b7c0f64065812a268202cc9a9134217fc0944043808619444d24043935a25dc02188af07ea0fdc45581528087144c06589ad17b21fec45581548043010c01089a500b21adc4d64059808608045d08059004226940608513105a10140d0819109ae26a44ec89a100fe019202cc021134a010c4d686b90182080414a81950572144c4168ba103460644003825110aa215c01889a3135601644d085cd14e60004570807d0f6a14dc39f861d0aa6266c12585850e4501660218201174202ba010c8570042214402182010b9e03044758069182e2e844cd81a30faa1c62012c2e706f61dc2010c9a1027a109428480430df61bd42ea825110a2030401082c3142e020402c811901ea015c3094021800e102406089a1084a175402182a311d61bec37a84a9027a094442a884d004a010c01889ad0042008c2ea8595000226ac09c839d094a0b9c4d481b50ee21fe421d8157036d00964d6859500021adc4d082010cce033427a84e7017626ac4d08083024627d409783e1172a31e40968103163a17cc1628a5f004a0bbc3a083dd0faa27dc0b7877081770c9c06a823b0c3e059418681a30a3e02ec13b80f301da31620a2c595135904e64d68d131345035627d85371295033633389a119d603fc1938525061a31e4012810280d3144c14a858e80c7174c2e485b88087215466f84f5135a01a40668977134a0c7c2528407128a257c031813905ce11740ab80d5008504e6252885519be13d44d68069019a25dc4d2866701fe010c17088d518020c9a06ac38f0445018e47584a508120c7c060803901aa040c4eb8a1700c60d1c28982e10b1d03fe0fc8bd681df144c0578ca081ab030414a8ae2819b215445880690bd610e421d8043935a25bc1828977134a102418f885710a2030401889a3080e23ac4ab830d0346329402b80cd0a12010c0cf89a90a7a24dc3e288c50b461f7c2b78ad0819b26842e780fe815323342804095824a2c92037cb83135901a64d6885511561fba018c031133e063c5d089ad0fba269428980cb190e29e454888af0ff613d404a4031933e01bc00382a1095a0c7c204803d067e02a433887ff135a00c418d80cd04021adc4d28c5900d2232c03e81370b260c32066c15f0542063c2b88a7113f203ba037c9ad133e02a406f89a1019a22d445980d5033a1e0c0c7806e81ab26b429b80510be1033606a80a9020e01444d240a981be268439285cf135204e40a280df134202a44d487250b9e0bf457c81df019905163c589a1135215f444387cf0f8a0b541084139926226a206fc9ad01aa17dc4d2897711562fba06ac9ad133e0354457831f0ff626ac2028513131d035606a824d10a6215442780a9133e268439289ad0ff620344d5899509ae26a4498817481ab037c06a84d500a226a206fc561135903562fb85611359033639289310c8a07d2054c9ad01522694328899e8153267c06f80a9019a035206fc7fb1156041a054c99f01520cd406f89a10b9e24f402b832f13520dac4bb86b70e4217a42d4813907a61baa09cc9851355037e32889a4819b267c45789ad1156041c32889a48193129c0af8c130f0901a64cf88eb0fa900c6253815f05420cb40d189ff065e00c454480c9134206f43168a6f0e4a01a2056c29508aa116417089f9198e0c3204ac1fd1356022420883a713f219dc5694049934202f4024408f9352131450f406f828a141c020806e8053267c0478b0300521f5c4d189ad03a60a4c0568095135a072c5ea8bd30fae268c0e981eb0d3607c435088ab000e231c3c086e9121a26b43fd886b019a07dc3e08313070226f44d0813300120e0c4e040ad85ba12cc32488ab132226a40eb8795125623d204ac9a5135a25dc0e587fb0fae268c0e980ad00fa22ac04a40ad935a037c00088ab144e169204ac007035a1fb427a88a8811f26b400387d71346057c55d89a512ee008424d82c6810f06b41c287ec80531f5c4d1808702be26b400381cb05261fd404a886f0052025443581ca805300f416e8029015a04e40478c7482731f5c4d184b314d22f4c581873305ce1e545f58a1b036e26a4498834c805312cc01e815f14d22f4c041807d16061ccc1738029036e2faa056c7b5043613d45364095935a072c3fa813b135a072c3fa87d71346057c003829317aa2f4c34d86a109ea25444ab80950fae268c4d681d305260b7432487c0812b00f425980950ac614cc4d4886306e21e5412d8b0315de2dca04ac9a302be0a4c28a8139063627e2043c9ad03a6001c51689ef03961f5c4d1829317aa2f4c34d86a114d232cc45081ad012a1e543fd8441176a1e2c5c089a5135200f4043852f08c225c429880ad082206ec5238c4b074606ac19e40ad935a256c3eb89a30be60bbc3a582c706ba12cc3b84087812a074c056878b135a110400381cb176a1fec450895b134a2e0427d89a911c61e540d687d713460a4c5ea8bd30d361a8453481e103c6021c3eb89a30396001c4d688a1035a2ed446589a4810f2c0c269851905ee0ab417780870ee22cac4e98a190cea06a418c8057057209620f1c7d7134600f44508a69196610440dd8a471606) (q (ReplayFast.packedGroup 6 0x5944d1803d0542057c01882cb03162bcc24c89a117561e2403e834a8033267c09789a3003226ac01a89a502be001c36340198f16046c013812f1346037c00c81b6806b04ac0978645006a1c444d54035839e0292013c02700321e2c0944027934205bc4d5812f004e24240e74027934204bc4d1803102de26ac4cf841101120a844d08887006a051c2df8027017100764d588d101a1006600e89a3025e01ec3c580bb133e076c00c8bc70ab626941008189052a102c27a813a80f71e2c4cf801d134621fc0c4886508260094068401d8f1602ec018864502c900661f789a90f16006c00e899f007208140918019015e009403d40af93560224057813501f501ee4d4899f040a1e2c09180bb0072268c03d87f1126602fa03dc9ab1352267c10280190f16268c091808900f602ba05fc9a305ba0c6c5b340198f16048c05d801d0036006405f82030d8202244d54205852a267a101c5e108d507e64d1818f05b903761ae80dc81ab0c1c18580d4810f07040038086802b030c00a872283eb070c0ce83008007076c00140f583b603d20a9c1bd02a507ce335899e815b001c05641f196f628320f7c1bd0e7106fe0de81be8307060c4d6407b80f6267a0f6c0cb0ac907ae2b889ac839f073c4cf4099800e02620f3c0071801079600388c683c70c745d541e189be21e2049cbc115da024a0efcae11741001e003899e83b7001c4cf4025804a26b20e9c0251359072e01289ac800b00144d6406780ce26b20e0c7fb135905b60b689ac826704cc4d641bf875e26b20dec977135906ee3fd89ac817302e44d64009801226b20dbc3f9135906d645d89ac83570eac4d64105820a26b20b4c169135906a653c89ac806b00d44d6419f944e26b20baca13135905ce68989ac82df2fe44d640a5814a26b20b2cd51135905863e089ac82ab24744d641478c9626b20a0c73d135904f63fd89ac827326444d6412f913a26b2096c5d7135904ae5d189ac82531f444d64123944a26b2090caa71359046e55689ac822b2d544d641118be226b2085c615135903f62c889ac81df16344d640d7916e26b2067c8a71359033645989ac817711bc4d640b192a226b2054c6bb1359026e35f89ac812f1fec4d64091917226b203cc6bd135901660c98a7080a709ec0544049935205046a24025804a11b44cf80250e222694024805313521fec02c89a1017a048202cc091134222ac0d6863b00f224ac311805880f326940038295064e102c4a584fb067101664d481d71256059a029c0251a410126012863b00921e2c6a840498ff6009431d80490f2a019a024c99f000e009438889a5180222ac31d8313135206b403387930f221c3427a8ceb0b9e22ac31d8423133e1d440d281110199009606b800500a226a2002c0050b9e267c00380d7180207dc03c87fb004e0a5452684a50016009403c87fb133e00142e78a4d0016221c06b86510c5a1c9449b857d00a203bc0a380b100b217a43aa8b1505ae212c10a851b05fe0bc415e402589c228a43c68595043215c467581bf007200cc20582e70ee20ee40b588b10faa116c3f2896506de026c0b0835705da11241598238800b035c0028051135100164d0899f01ae03bc3fd800510d6033c029400580f21fec4d080d7013a02ec49b84a5009218b415a81f7004e267c14a80050d7e1bfc35e86f708f2002c62787431a1e10b402889c70a4e19ec4b4860d0cce0c4c01288c10a4500164cf8007017624dc25289a101ae30040fb80790ff6009c14a82190ae2337c6758951000a11e400584db0a62343c19382e7077222c431683bf11d216fa029c479000b1fec66f895712a2035c0fb899f000e15c467589a1013a02ec49b80490c5a0ad401386f90baa174c29b8965130e168c22b867b0d1e18342d080570b02210c41e85db0f7a0014095844b104d012606b89a1056a267c0038c0103ee01e43fd8027052a014c3288a57053626a4287809d01fa025c252810b0dfe17542e985370fde012408d84cd03b60d3c0e881c1179e091c337410b833e129423c800b10d6343c0f6832703b61ed417386d900fa0d143ea836881fb267c32889a1056a001c60081f70ff60a5435b87e519ba06bc2b888b111662cd45ed804908f2102c4378c5681af1c444d240cf8eea04a203cc10b133e048c4d0831f0f2a1fec4218027052a03f435f86fd0dfe1adc37b827104d6216c4d2811500f2343c436831d00ae035c067812d004e1e5414a807d08e60ecc29b894b1312125c52b412d892e0f0a067c2010d6e269414a8325063a04340098499092e033a07ec99f0246268418f87950ff6210c013829519be255c07e81c9038e070c459838b0e7a1fbc4d28813056a11e421783e90e021be402b8989092e295a07ec7950ae208643fd81231342009c4cf8295063a0c945e180fd063a0c944fc8007052a0dcc45a852d0fde01f4266821d0c3e058422440fd966a09ac687810d01fa0dbc020898b190a0c3a085c9a9062d035e3ca899f052a226c4ad80d70e8a14b4386807d021504364fc84a5000e0c343ea81570cb20434609832682531bfc4a44123863e1e54696817282330dd41078a5105a6276466d40fd852a01f406180fc8207233c4d140f593520d9466d8cc5134a180c1f88a5106ea2fec169855714621ecc66440679156019a079c99f0c9218c416e40d58612) (ReplayFast.packedGroup 6 0x68c423810f000a267c05e8295006a16cc0ca850b12f612941738038805b267c0d1836b015e02f40368a89005a0c940178033135205cc4cf8295134a06f40b486eb116201445b9832680db2ed44d240599716009c4d28875038e05b2028c4a5042e0b9c1b4404d987a0662020c99f052a07f40d082828073009c4d281bd031a03144fb4017933e004c00b81fd03bd00d64cf80bd0a1e0afc2d94027812e009a012c99f17b100164cf808101d2025c00c80eb006201441508005006a000451489a1007a009403e8039017e07ac37f8478804b267c0af82a10326009462f4035933e03a404b804d000a014406d8937003203ac0408041043231ec01c807d006a03042e98b35132a0dcc30c899f007a1a14296819300b20c341a584e30d222f7a020c99f010203ac00280bb01b6014449b80e9012e006401882a10402026c03c8145157a313c4ca8b3517b60dac642857b13421894020878903c601f40c9805900ea01b43488d08800b267c028808101d6057c1508019006203a404b80db134a06f42ad8107035e1cec0f580cd166a1f8c3a38bdb031e1894002836f00d901464cf808101d6057c1508019094e03a404b8051134a06f42ad810702621cec0f588b10e8e03240c781cb0371014600c8051135103b6276818481d7268c01280e9933e101a070ca35033101ce57d8072803b267c4d584f10112007403985dc81b7029c4cf81d3123103560ab843b15e102ee4cf8083119600e410081ea805b267c0d1802c816b02d44d640b7829a26b2056c8ab135902a610081f70d9d029e203899e814b0d7c447408d9352336c046409d90de21ac1ce408d998a0d9a038c04b06fa01c442e406784f60f644d54053894a075a002c0050031012605781c90386047a01cc15f054224e445440198152269401c81f7003100e614a899e80332dec01c801904fa26a200cc039036a076c5bd80e10f2a267c0578025134600f425980a9134a04f40248039015e00944d185cf003101264d0819f0f2200d406d81450e1a030434a896509ea02742158269029601941934039807203cc5bd80a91256267c3df806711fa060c3ca84b51a4e02bc4cf8103134626940f3851d02be079405380ad038206c405d833d0ee202dc31484d116d6075c20c8257111e2c2a01cc0f316f602a4495899f01d200e403381670f2a01244d289a1013a2d1c15a80bd000e075c11b8221032e102c62c812701da13e427680f10879012605289a8807303a40798b7b015224ac4cf804900ce059c3ca80a5007101264cf80e9198a013c6c780f3000e2fec61d8b7b0152269449580af1782122c0ee8c470c0a012415c87350e3a28cc03388fd02ce023402980f30149014e3ca890f0f6e26a466d876d06ca075c50480eb1a2a2afc272809706262e1c4dc853101aa001c5fd8bc1091607746238cc519b6282455f89a9005230444d280af133e0fbc11b8d4f167210c45948aed01260f1416980f5023228c4029839681ab102c06a89a5015e267c2058c590cce13d4045896105e6208422581cc81ab07ac4f6831901a900e64d282b30792079c4d481d70a320c9c01c8c8b12fe12fc26481d1081e10642c1404981e602944cf80fb125603cc61d8d8f01d2023426c80af0aa6193c033879516f6059c662804f000e02a45fd8bc1091607746238605134a079c4d48cdb009206ec1b283ef141203ac09b89730816345427a8abf02761fb42728d2b09f6277c19c84ef16720ff405c8a5106ea34c461a8d9f0a5503ee49580f31876363c074808d09b202bc2a9864f16f61edc47e890f00ce1e540b38cc5133e013c00380a917f62f0424581dd188e18140148c11134a353c04b80a500120c4c4d48cdb170e0d940eb8a090236001c0548bfb1782122c0ee8c47198a336c50489a91a9e00a4608892b015e267c14e86551a2a1a0c55f861f09ca10c407d8b3907fa271405c8a5106ea09ec5c4839701ea2ca4576411b975a105c57289c5017229441f384dd086203ac68a837504f62e241cb89d501e903ee4d282b5046e0902046ccc5133e013c00380a917f62f0424581dd188e18140148c11134a02bc4d18baf014e0a7420b8d4f1a2a264c05289c5017226a466d8253011a0d9452884dd06ea10c413d8b89072e275407a40a793460c6c05340eb81120bac1128c5881d303cc0b040a9933e0a5407980eb015203a40df806681ef146412a8c5281d702bc0de8b7b0dd503a60dd80ae81bf183c34186810572329a038c037024a01c206ec4eb17da166a04ac0eb012902fe2098788817726a444c8b49027202ec4d1899f135224a444c87f9017e1a5c2ea8018817f0a844d48509035a07b44d08ab71126238c04b8c390572083205dc9a901d226b205cc9a518220a92057c99f080d024614a809880f726a41b1835480bf1e4402f81be809b035c048804c80bf07140ce81ee809b2cd401a403b9352013402f85ba806b267c00c89a3004a101a013c8af17b2267a00cc02703aa26944cf801901ee057c48c86c7004a26aa013c097115e2f644cf4019803226a44cf8035084e009c01a807b133e0a843228019135226ac04b8b7b034a019c0128b4b0f221c3427a82dd01ba076c0fb814302b20b8401d407b8c8a26942ad871f02e900d60da80278c8a2dec49581ab003201444d4401980321e2c4cf81230c8a101c04b80251aa6))) (q (ReplayFast.packedGroup 6 0x55c3c086af012a2e4c27a8113015500be4cf80c7066100b600084f706f100760008795143226a401682b3055600bc0198047003900be000899f0f2a26a40f383270f02014a016c99f00021e5450c8005135214244d081e7002a26ac04e81f7052a03e40ca80cb018e030c59582f705f20c9c0fd8033007e011400e8243059d009e000850f056e12c200ec001133e00144d4802705f21e5450c805703ee008c0618ae1003a2d4c4cf87950f0211fc3b84027933e26a43ca835b0852107452f87810ee1008e4cf8001000a26a417c81f7052a065415c801d06de1e4c3c888ed0c65007615c87d5061a2b841db861f0afd00564cf8001000a079c4d48795000e07dc14a808909d201dc04c89410f6a090c00c8a9b079e031c19881950a860c9c15b82f705d20db41ad831108ce056a009c99f0002001c0fb80131282267c0098781011226a43ca80148027267c000801303ee0a54003801d0036008c62c401d802626a43c08795002b00044cf81f7052a001c0f380510a32190a009c9a90f021e5400c899f000226ac5c58005000e07dc14a84a5002633ac27684e708aa127c64a8771014a0652009c99f094a020c04589ab013a1464639866c801700044cf81f701962e842048084800300640168015001626840138b6d014e267c00e89a9062e00bc2628027005a00540188859085a01ec09184a503ae004c16f8007052a269401c80311352267c00e82e1000212940178919062e13140168015001626840138859105e048c0c080351406015c16082c9006d00e633b806b13f201f42a5807309ea2dec44a4031804e2694477805e8027267c00e89a9005e0b7c0cd800b1342009c14a89a5037a004c0fe803101aa1f540ab89ab07aa02b40d3874f02c6021c1ce4031933e028c0448030803b00b400a800b1342009c00e89a9110e1f6200ec99f002a002c4d08027005a1f64443842d134a06bc0178007052a00e404484f10d86024433b801d005a005400589a1004e26944358115155e042c0aa881902d900760ec805f0352054c4688afb003a125c01d4039802a002c4d08133135500c64cf8091014500b600a800b134217342e48027134a30fc0168849009100b64cf801501820a54018800b1342173401389a50b9230fc003840700b22e9444a84f517c200040d7882f1026050400c899f005e26a416f8407011e0274016810c8063002c4d085cd0b92009c4d281bd040201ba017c9a5004e00bc018803901ae225405889a5037a002c4d08639003224ac30e80650c6218343074039801600bc01889a1006e07d44d24037806e00d600589a1004e26940ce8155102e05b2018c00b1342009c00a882f134a06f40908b85001604444d0402f933e101a00bc4fd01c1005600c899f006a26a4017800b134226943958005006200840218017134610dc44184cb05fa027c00a830d000218ac498800b134226a42be8887134a01fc1094035933e032c01a8085081100d6002899f004e06a45d0402f933e0034008800503be009c0d4402d933e001c14a81ff0059002e4cf8007005e26ac044800b004e0a5401a84f503522bea01ac9a5004e2dec44a402f933e002c05e8027000e0a544d28005176a05745bd81a9112a13d402d8019005e120c24a8462805f0a0c2488658805b01f457d400b8032267c05780bd004e0a544d281bd005a015425280050016066c15d81711a960314100831d05c217b401c812d0416325a005c99f094a01c40578005006a0a5405e806502a201044d28061005e0154025800b00da14b41b780b480db267c17389a5000a1dc40b589f70fe6033c05b400b933e00bc4d28065017a0a5401a8061015e1494036800a80eb267c20c80ec80e3125c4cf89a5015e019401780bd052a00d4030804b094a015403882e70ee205ac5da89f680e3267c4d280af00ca00bc05e8295006a0184292800b00db009c4d2810500da081c07e81af0af608c2025c1bd116201b43754037804e26940de80ef00dd002e4cf8027052a002c0f94035933e02f40578055005a08040fe81ff13f21f5429684a505c200d414a8037025a082c64b4037804e26940de85ec806b269425282e1176a27da017c99f005a129402a80bd052a26a418b80530a4a00bc4fc82e10ee22dcc28c402f933e26a418b805500a6001403280bd052a26940308195057e00d42858075006e01e4193807100961874066892b0d0618bc31580ef022200ba025c99f13520c5c02a8053006a001405e8295032a0afc2858075006e01e4193804b134a26a40de842b0c3a131a03cc99f134a26a418b8005017a0a540ca82bf055e0184003806501061ed412f8bbf0976286402b861d0afd00de4cf89a9062e015405e829500a614940f94035933e02f414a89a500c226a418b805500a614940328151006e267c02a800500ca02f414a8151032a0afc4d2806113520c5c0298525083201d430e8035064e01c449580de806f0e7401ac99f134a18744d4842b017a00d4495803680eb267c003829501ed01b60b4857b040d01964cf829503f1015602a818f02e6268a02ac99f052a05cc16e4051933e0a54003845308a2087201bc09f0c3a0f8c02a85e5023900d64cf800701060a544d281bd015209843684033933e268c01b8a86805f267c09280bd134a26a4215804b00ca171404f80fc805b267c0168525133e) (q (ReplayFast.packedGroup 5 0x221c0ca82b9002600842388631002226ac04b80090626034a001c99f000200744888cc5009e001461d800717f6142459c84c30802003c06c8c1f188e18145e080111356025c00689a10e9e241448788e7002a363c0f38d1503ee00a44d48cdb011a002c1b2839d01ba00241898d4f003633ac2188b8712e613d46cf8b29112a04ec0498aed182234ac00f8391000603d400b400f8002267c00e8911096a001428489a1002226ac04b800d000e07dc14a82b301422b040c389d1001e017433b8497085a0a3c04782e1192a316200ec00d03e100560068015121607c200ac99f134600f454340138002267c28481f70212002c5d08191027d00460088097015d004600c8001133e00140fb800701120a543da809900ee003428483cf0022268415b8a81002620bc0f48001133e001c0fb829501120264278886b004a03440d980c71a75004e0068001133e001428489a103ee0a5432880cb022e135c0ca89a313520ae40a740118002267c00282950112026400681f7032a031c06186770faa0b8c3b989a908220174448400d801a025c057400d803200044cf800503ce00343c589a9098212ec3ca800703ee0a5425284890f021234243807500d2177c3da80e501c60e745d589230ced003e4cf800103ee0a54244848d051100363c580050026363c00a89ab1a2a003400c800f0002267c006800703ee33ac27a80ad1129003e3c08001133e336c61d800717f6142459c84c3080207741e480d9017207846088bc101ce03744d089a9004e07dc67584e709da13d40f3801b12e609143ca822d001601940338d4f015a13bc5c487ed075a13ec6958d3111e623b4008801b0d1a367c1bf800e8023183c30f828d047e2acc6798526801f3144026400d803200044cf8013002a26ac0f389a90f2a001c0fb8295013a009c006817b02f205f40bf824909ee139c2f787b501fe022c03e802d064e00bc18687d505f20d4400783df10460bbc1d882d8801f05dc223844f0f020cdc1ce400d933e00044d481e70a3200044cf8005000e14244d081e7135200544d5809d0f2a07dc14a8a19003a0bbc0188001133e1e5450c81e71352003401583270f02014a006c001133e079c4d480151356027454380230002267c00282b305560ae400e87951432015c4d4802703ce00544d5809d03ee00340078011018e068c19881df173a0c9c28582f700a605241ad8b2b0efa10740ad80630c56297c0808526804700044cf8005150e0acc15c87951432015c4d485091342008c4cf8795018609cc13680b28047008c1ad84211656018c2e6892b0f2218ca018c0f9032a032c59582f705f20c9c33b802b06e6) (ReplayFast.packedGroup 1 0xc8065133e00040028509134200444d58097001a07dc14a801d11ce243c007800300ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000000000080001000000000040060008020000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000000000080001000000000040060008020000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000000080001000000000040060008020000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 87, 101, 102, 114, 156, 175, 219, 231, 235, 250] 0x400088008000000000080001000000000040060008020000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
