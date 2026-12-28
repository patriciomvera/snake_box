import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x148689510)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1ae15c23817) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x161ebc576)) (leaf 0x16e29c4b837)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da394668ad)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x148860)) (leaf 0x1762d459893)) (.fork (leaf 0xf617c2d853) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f87d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca334628c3)) (.fork (leaf 0x102169) (leaf 0x11b806))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1d239c63867)) (.fork (leaf 0x1822844f821) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1736df2a0)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe61ac31843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61cc29833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 43 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 50 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14d693524)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c857) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433865) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x168eca592)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b45582b) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14a8e4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742d855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1b235c6a859)) (.fork (leaf 0x13224444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14b68f28a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x112a23))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394718c5)) (.fork (leaf 0x17e2844f89b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1656c3298)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1498e2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x5a034))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee35c63857)) (.fork (leaf 0x20220438861) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1528f4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xda1a432845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x150e9a28c)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b21642a849) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c71867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14f86e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431843) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f636c6585b)) (.fork (leaf 0x340580a012223846010) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1da3746684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15eeb6294)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742a81d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23a472869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15687c)) (leaf 0x10e1bd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023846e8a1)) (.fork (leaf 0x1422644a889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233464851)) (.fork (leaf 0xee1cc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14968b514)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc6b877))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2b9)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10d1e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14c8e8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b633c6588b)) (.fork (leaf 0x10a16d) (leaf 0x120890))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3345686d)) (.fork (leaf 0x1722a453889) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x156ea6290)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043e879) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61b435863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1141a1) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee65ca)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xca18c22825) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 43 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f69728c)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b21e42c857) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ba3544a855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c631461883)) (.fork (leaf 0xe21a433849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14e8ec)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a224446889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762bc558a3) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15deb4294)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19226444809) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 49 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c691520)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c2a819) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14d8ea)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842f851) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x15a6ad292)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x72064))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 48 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x152e9e28e)) (leaf 0x16e2d459893)) (.fork (leaf 0xf61742d853) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14227c4c821) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1706d929e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc39833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x160eba296)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2d81f) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x15787e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 46 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 50 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x148e8a512)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a859) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2b5)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1a433827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1626bd578)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2b81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1181d9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b63346588b)) (.fork (leaf 0xda1942682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3945686d)) (.fork (leaf 0x15229c52889) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x155ea4290)) (leaf 0x1762d459833)) (.fork (leaf 0x1b617c2d84b) (leaf 0x5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043f861) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x151872)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219431825) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 43 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 47 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1468dc)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b849) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x18e31461883)) (.fork (leaf 0xd219c32829) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1696cb594)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f636c698cb)) (.fork (leaf 0x14224446889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762b45588b) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15d6b3294)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23646b899)) (.fork (leaf 0x19224444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1131c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2b452825) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x181efc2a8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x111197) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc33857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14be9051e)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x118a2f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea394718c5)) (.fork (leaf 0x14227c4b81f) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x165ec4298)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de39c678af)) (.fork (leaf 0x1d22c454889) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x159eac292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2581b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee35c4b857)) (.fork (leaf 0x12622c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17aeee2a4)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 44 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1478de)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf617c2e85b) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d875) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c634c61883)) (.fork (leaf 0x1d21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1822844f899) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16f6d729e)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xe61ac33863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625449883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61d439863) (leaf 0x123896))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14b8e6)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfa1742681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c23646a899)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x109145) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 54 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c23827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19e2444788b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622a452889) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x157ea8290)) (leaf 0x1762dc59893)) (.fork (leaf 0xb614c2581b) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x2022043c861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1662ac51883) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1776e75cc)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1ca19431825) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14fe9828c)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642a849) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x16c6d129c)) (leaf 0x1722d454839)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a3144684d)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc5582b) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15e6b5294)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21742681d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23646b899)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1857032aa)) (leaf 0x17a2d45683d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 49 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ce92522)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b849) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1686c9590)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842e859) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0xae15429843) (leaf 0x114a27)) (.fork (leaf 0x1762bc568ab) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15b6af292)) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21742d81d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e31c61847)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17e6f52a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1a233c66891)) (.fork (leaf 0x102175) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 52 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x153ea028e)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a432829) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1c22844f891) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1508f0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16626c49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1616bb296)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc217c2b81f) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd219c31827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e29c4782f) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x148e8a288)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1626bd296)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfe17c2d857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3946686d)) (.fork (leaf 0x1131a7) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1488e0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2581b) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f879) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x104169) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d239c53867)) (.fork (leaf 0x1c22844f821) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x173ee02a0)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2644a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2b44682d) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 43 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14685c)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b849) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b23544a855)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c32849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1696cb29a)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c32863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762b4558a3) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15ceb2294)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2a81d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15224444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda19422825) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 49 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14be9028a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21642b855) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4d81f) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10815f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1596ab292)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5b036))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae31c4b857)) (.fork (leaf 0x20220430841) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee39c63867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc558a7) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 48 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14785e)) (leaf 0x1622b448831)) (.fork (leaf 0xf21642a819) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10c17b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21e434867) (leaf 0x11a804))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14f8ee)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe619431823) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x123816))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x15eeb656a)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ba1742a81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1568fc)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x102145) (leaf 0x2023846c8d1)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 49 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x149e8c288)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2bb)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1646c1580)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a453889) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1576a7290)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b617c2d81b) (leaf 0x87))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2022043e841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1c629c51883) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca19431845) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 51 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14f69752c)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642b819) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16bed029c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f636c6985b)) (.fork (leaf 0x16228448889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15deb4566)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21742a81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1e23a472869)) (.fork (leaf 0x1111a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x184f022aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca19422825) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 45 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 49 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14ce9228a)) (leaf 0x1622bc56831)) (.fork (leaf 0x1b21642b855) (leaf 0x2023e46c8b9))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3a472865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1686c929a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f821) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be36c6989b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a23346284d)) (.fork (leaf 0x1de1bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15aeae292)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x104139) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd618c2582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5582f) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15369f28e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b61742d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a432849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1822844f891) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x150870)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1c61ac33863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x160eba572)) (leaf 0x1722dc4b837)) (.fork (leaf 0xc217c2b84f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b235464859)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 46 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 50 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14968b288)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x14c868)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be3746d8d3)) (.fork (leaf 0x11218d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120810))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1622a453889) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1566a5290)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf617c2d81b) (leaf 0x85))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043f841) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1121a1) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 43 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14ee9628c)) (leaf 0x1e22c457831)) (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a433865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x14e86c)) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1b634c6585b)) (.fork (leaf 0x16224446889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da374668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63d479873)) (.fork (leaf 0x1762b45582b) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15d6b3564)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646b859)) (.fork (leaf 0x15226444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x15587a)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be36c6789f)) (.fork (leaf 0x114197) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2bc558a7) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 45 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 49 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14c69128a)) (leaf 0x1622bc56891)) (.fork (leaf 0xf21642b855) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045f8bd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x165ec4586)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842f859) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1d22e454889) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x159eac556)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x6a054))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14622c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac2582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x153876)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5588f) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 51 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 48 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15269d28e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844f899) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16fed829e)) (leaf 0x1171b9)) (.fork (leaf 0xd619c31843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2b45582d) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1606b9296)) (leaf 0x1722dc53837)) (.fork (leaf 0xc217c2d857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c23646a859)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x10c145) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33857) (leaf 0x12781e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 46 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 54 6 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 50 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14585a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d239471865)) (.fork (leaf 0x14227c4d897) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x164ec2582)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2b81f) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x149862)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b616c2984b) (leaf 0x5602c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee35c63897)) (.fork (leaf 0x2022043c841) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1de39c53867)) (.fork (leaf 0x1c62ac51883) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x152874)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xea1b434865) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 51 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15069928c)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642a819) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c631c61883)) (.fork (leaf 0xf21a433849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x16ced229c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a22c448889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c436869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622b45588d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15e6b5568)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23646b859)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x185703604)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1cc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3945a875)) (.fork (leaf 0x1de2fc578ab) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 49 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 60 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14d69328a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239452865)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x168eca29a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842c821) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e2b45588b) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14a864)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b235c6a899)) (.fork (leaf 0x18628c41803) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2fc588af) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1546a128e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c63857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c48821) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x172ede2a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x10813f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61dc39833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2c45688d) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x161ebc296)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc217c2781f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2bc53827) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 50 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32dc28c42c5941e2b7c56042c39206235a160ca1703090a1e1438c54857f128c2b142bd86560c940c142b3831209a44aa89d08107020c3658c56847b0ccc11e42af831e211c3ab8750854705ac28842a1908e2f745e3429f905220bc125429b8ef2201214cc28719520a0213dc27b12450a5e20c8415030d0a4660f8bd7170e30e2147c009184a2e445fe8c3a85172f545f9826e851331444ec89db10ca21b45eb8bd518ca09ee4538279914a09a213bcc510eae219413ac8e911d63192138c9cd1a222742137cbcd1a3e2f22136cb03160a0612134c9dd13ae0622133c4a50b8d092e52d824a84cb2b2c5628c6484c7059c519824b94be062211ec32f0305023e047823e84771de45828750846f203c67a8808846b045c08c818684670ee41db818282cf315c5178167146508be2e98864845b0ea41d281828457440488841bd837a3d12114c1bd1e8508960de8f40844706f479f421f837a3cf207cc0f91cb1087607c8e56841703e472a420981f2394a103c0f91ca106c60d88e4a840b06c472442038362391a100c1b11c8907fe0d88e42836706cc71641fd836638aa0f9c1b31c5107c60d98e2683df06cc71241ed838a37320f5c1c51b9507960e28dc883c707146e341e1814e36aa0dfc1bf1b3507760df8d98838307046c641c78382362a0dacd7d038e06d46b741db838e35aa0eccc4b0f01075e62586e2829f31140a741d5941e2b7c55b41d3901e337440641d18766060a0e7c77310190736409875d0f99072e00388e91152248a0e4c73b0e7a319202dc05b0305070e0c686c7140a1b020decf3900023cea0ddce2f0eca38c20dbc18d1406286c62b807d00f1025e04b8c52836738840c78e22836338fc720816d82da314a0d4ce5b1cba06763d08c4e81f339340c98e4e815303e46fb400b8016381c6fb819d001606e40e28e07015236f46e68ddf001638246f38df0833b37446458dd2815337dc6d98c7f1b69002e0e480a9038a373c0dc8dc1038636c40df8da1036206a40d981b703760674005910f221a34c2005c00b1a7d06760ce8d4c837706ec6ab41b7836e35920d9c1b31ae906a60d48d84836306f46c940a9838a06e405381bf0382378c6f28dd31b9a36f46df8db51b5a366c6c681cb036a06c46b68d6f1ad235740548d5a839735f438b8d788393379c6fa41c7838e35640c58d5a838f06c46ae41c59b8606446e241b9814e070c6d740a7838a071c0dc81b5036235fc6c08d791ada35bc6b48d5d014e356a0e3c1c11b1d07160df8d9c8387070c0e081bd1b21070e0df8d9e8383361c0018d88837f36540c68d96837b06a40dc8d82835306cc0d48d72836706dc0d98d62836f06ec0db8d54837706ec0de910d221634ba0dec00b1a7906ee0ce8d4a837306a40da8d70835306cc0d48d60836706dc0d98d52836f06dc0dc910b221234b20dcc00b1a7506de0ce8d48836b06a40d88d5e835306cc0d48d50836706cc0da9109220e34aa0dac00b1a7106ce0ce8d46836306a46a781b1036644148818d268367002c69a41b1833a350a0d4c1a90362441c8828d288363002c69b41a99a8a06766248d4080173114699400980123354005419b8012334c00541998012334400541978012333c0054195801233140054007801232bc0054005800a31d40034193800a31cc0034191800a31c40034003800a31bc0034001800231b4001418f800231ac001418d800231a4001418b8002319c00141899896311c63041879892311462f4185988e312c62e4183988a312462d41818016310c004417f80163104004417d801630fc004417b801630f400441799836002a0bbcaf3001505d64bc800682e725dc003417192ea001a0b7c973000d059e4b8800682bf25bc003415b92da001a0acc96b000d055e4b4800682a7259c00341519256000a0a6c9250005052e3cb800682931e5400341478f26001a0a2c791000d050e3c78006827f1e2c003413d8f12001a09dc787000d04e63c28006826f1d3400141358e96000a099c6fb000d048637c800682271bdc003410f8dea001a086c6f3000d042e378800682131bbc00341078dda001a082c6eb000d040e374800681ff1af400140fd8d72000a07dc6b7000503a635a800281c31acc00140dd8d5e001a06dc6ad000d0366354800681af1a9c00340d58d4a001a05fc6a3000d02ee3508006815f1a7c00340ab8cee000a054c66f0005029e3368002814b001c33580048147001c33480048143001c3338004813f001c3328004813b001c33180048137001c33080048133000c32f8000810b000c32e800080ff000c32d800080ef000c32c800080eb000c32b800080e7000c32a800080e3181c004406f8b5e0022036c49d001101ae24b800880d30c54002406785aa0002032c2cf0001018e0c3800480c30604002405f82fe001202ec17b0009016e09e800080b302ac00240578152001202ac0a70009012e0528004808f028c002403f813e001201ec09d000900ee04d8004806f0264002403580de0002018c065000900ae03080048053017c002402780b60012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x315a297c0030d6114a60ca8af68a1f063c0a043db87b6315a1efc3df18ad0f961f28c568943065425043e387c6315a286c1930f31142e0c6807881d703ac62640f581ea3132076c0ed189903be0778c4c81e703cc6264509831600b2191c005064507660b681d88a0f063c3a842438486314a122c24518a509061208c52848f091c6294505964e3162280cb2918b113fe3e58c4e89f31f1462744f58f9a313a279c7c7189d13c65958c5889df236c62a44ed90ca3142275cb2118b10a0e1418c54850b0a1462a429985323152274c18d0d81139e46b8c54892f002431f41f38a5214bc63141e59a2a26ea0e0c683189d02de0f980b71c2a385c7068e0b1bce313408f8df71bf637ac0e08dd10e12374a05bc1e51bee125c6268de71bd607046e880b71ba50dc67fc83711ff5138e62a88d519fa236226dc339067e060a065c5fd02d606ca063c0cb018e060a26bcab71a2a2af2264ce8f10363a42165c2cb18b11316573897f13a112ce25781828963002430d863e893f062c4c086990cf1073e40981ce893b29d453e8c648937159465e8562887710ec6bd41e583ca37fa187c30f21a9126618790d2892f0794700442d885a369a20fc41f1b6d12566298095056a08fa1c2cfa9070a3eaa249cff914c23fea248c69b171e2012243c98b06762ae223fc005030d119e78f81c51e3911867788ed51d99115e7d489df1f55114653b8c64889b240c469444b80020e7420a44498e0e234a223c30b0a35110e0b5851888830ba462b443f98a617f4046823e887b314c123823f0a3200f41df4417897216641c744138d922b541fcc26907f206221e5cbd717aa31921c7c56519721572155ca5d14b2319210cc6cb03d7313407a8c7901e107862fe823e838b241462a82ab18a506e610d82190305035606a80db136906ce2d383ca8363062c33c40f9940a28040c240d3882e104c63140a99f520e3c7d540a79576346455b400b887a10fc07c81b1037e38f40d981eb03c2002c05381b9038a38747058e1f1ba2379c0548dd11c16368c0698c4c815336ac6df80a91ba638343878db4815337346dd8dcb1bc237c40548e0283c307846ed8de71bdd07ae6f381eb1be238140058e1e887f06a4733443d9cf239a20fec1a91cc906fe0fe843d03ca38140df81eb1be510f670d81e51bfe37dc70c8e0d191a382a0f2c1bf1bce37ba0e0c1b51bad06fe0da81e11bb906d60f2843d087e06fc0e0843b036910fe2168da8887b107c6dc443b9aee1a746bc44399e56001c79644379eca00147b344359ee6262c7ba4433a0662bbc81a4431886231648548b83214d10c6853857721510c3e18790d1078a433a187c30f18b110be878819b21e507b687c800921f507ae0f08de103da107c0dc8dbc83c307ac217842d03c110be20f8dba885b368c6288da501063132213cf59061a3d5a11fc23f18a5108e3b18864883f36cc04b8db4883b3e8c7db8fb91f523eac7ce8cbf1f291056182833905ad100e3b9880a87fb31640ad815316410fe64a289be87ef26e44df868102a606221f9c001065a0fca1fac9d3139a056c348818887e70b7416b43f198a21d8c6288bdb11da21aa1f7c86b18a10fb63b1886a87d7279c0c443e798b205cc0af8b2487c331445ee88668277421c29690888243202409d80dd0311042608481210e510f661e888a705cd0f565168c5687a7218c628413b900a04ec40443d1915622bc13443cf9ff23fec1a58a7f18ad07461d781d08493092462943cb861614421e4c7c9189d0f165f78c50878715b42bc8c6284fb315410681ab0c4a0a9c13e43c182d208fa1dfc5230a4a061a1dec0b9017a060a1ddc4c30982060a1d4c9f113ee0622082c72b020a1c9a1ccca2f18ad0e5e2e884ab0b8d0e565918c588727421c5b190888723092c203838d94f62a040c4438b957e33ac56043878aca32ec2af43838606148c28d8c930a290e0656c8ae518c90dfe77082571dc50de6418882f18c90b0650c82c086ef260c0c2402f805e3132187d0cf21a20c3c5ef8c5686cf165c1b34375901a3364405437194e229ac0c4431f95d20c7a1b6ce951d550da65738ac286cf0c2c1bd436398aa1e7446e4361896a165c2ae435f946e315a1aec961172a0b421adc4b506af16642ae427f84fe31521a9c7590ea10c7e488831e86a3157466485608633165c18c4197a176065c85e434f994e09fa1a6c97f157d0d2e7fc841b1ff50d260c48945146d0d1e3cd87ca86833f347f0433da08206548214327a1b60c9a19ac95703110be617c90e4864f0be48714315862a315a190c79b0ef20aba18fcc2518750c76481891305e2314a18bc3170e590c6e0b7817313690c5e66c872e85d70bac18b43198946157218bc94f18b10c561f08cb107c50c4e40a881918c90c46843852721110c3e86785d921a10bf65cd855c85f7274c66e89d085f3437c0cc90e085ef09b45e242ef942a0bba17ac9db16f626e2179c97f05890bc662a821105910bbe509818485db201467c880685cf27644ed8c6485cb313c16c87570eba06140c48983127226da16ccc4f0f8e33e43e242d597ea2ffc63242d392b22722167cb89059e33342af424f9dc2093c77142d19396344c4e442cf97022e2415f8c58859b313c3e289b9028e09a2165c94b17b22c8a140c28118a9098e1318c56859309f462a42c78a2e)) (q (ReplayFast.packedGroup 6 0xfae1f588ad116219921f5c8a9116222cc45683eb18c919964f481888cc7314c046824100aa011c0794661842e0854319465f8ec22dd4275465d91c61e7446f465b8b36165c4e44131835606b40e8412f826204bc63146598f561ea40c24657812e02543934655927a25442a940b5890a02d422c4653971e20644044121939227340ab81208ca319fc0d844a98952129c0c145a982d617f406589d1139a0c342d485108c9f315c3638bed0c9b315c4a586268c970624134895713a5192662c84f10a02251c3b0818882df14040b783948c8f2bec57e81848c8b25042a9463d98ae1b242b781330a7107e62b9863c83eb07d40fc8296828308340a0464396be2d840c446418976128c25a8c590c7f2f6c5e3424998a6091c64082488c7b157c64f8566896712b4259463b85b614ea31cc3090a7518de16f853a8c6b033424284588bb326ac4d88394878b0f142ec8c5888e711cc56a8c568c670d0c1a281828c632bfc58081848c5f2bfc316c9590aa518ae803900906963fb47e78fd885c30b7c170862798ae2b241cc461b98aa1e7447184ee852314842f2851a83372b340cd88eb0521185e62680f518f603ba2dcc5730652158a2dac5fd02d214422d9d06520f1089682a9029044916c67ff90128b5f3f547f745ad9faa3fa22d5cfaf1f89168e0f18f988b233e147cc44399f0a3e7a21ac439086916267738efc8b0f3aec76845859d763b5a103c2071d55150e7378e86835306a474044679cde3a02219c43308ce16e482b44338866419a233c451044a16d48154451886e16cc80a4437886216c48004431884e16bc7f54427884e16b47eb4427843e16ac7e3421f8406119c7d8420383c610dc7cd41e3884e078c101821f1e9d109e2138f8683c710c40f185a31e2910c615e85911dfd0af615e85891dd10af615e85871da50af615e85851d790af610384511d59081e0ff82071d2d07fe0d481ff1d0506a60f781a91ce100b6007800d0316013c15e802c80f3063405c807d041e01e2217c8eb03362b4c5c38beb18710c3e5ce878284b718c42a141db8c62096a0dac1b51bf6076c2188e1283df06d40f7842f1bf9065e0cb830e8b7716ec18745bf832e16fa30ac5bb0b7d184e84290968c1f420c84b460ba10a4252304d0832129181e82e90728c0b41748384603a03e107a2f9cff7201917b67fa900c8bd73fdc80545e99fea402a2f3cfcd1fc517867d28fba8bbb3e9c7dd45db9f4e3ef22e9c2231f2106f678481bc8b8b3c2c0de45c39dbe3bd210eceb31d8d002e0058ea2836b08740da8dd8843b37546f641eda1d207b2102d0e703d907f687490ec83bb439c87640b7816e3a2a005c0b700163a320dfc1dd1ce502de2e181fd043a081405b81bf1c75170e0ee8e768b83077473a41eda1d607b217cd0dd05f10c3e866830e8b7f432c1874499a19212622ded0c70931065e85281968b77428c0cb443ba13e10ea216d09b085910ce2dc9052883f40c420f4229a05e08a219ed02d067a10cc81d433d867a41222dcc5b50b72409c21990368b730cf482245b5a02216ce7fe85b19fce16be7e985ad9f8616ae7d684679f2e10de2138f8284473d54111420b9ea6082a104cf51041110d67a68202884f087c21a84371e96109c7ad4437886e3da221ac4351eed06f678d81bc84033c6410041f19e2e07c221ccf1303c5087e2d1821f08723c442338f20887310e479745a39df6164677285899d9e161e75c85859d52114674982079cfe07fe0d48e6c83df38440ed41a9886206a410381ff1c66383c0f741a98352397a218cdf9085f37546f441c79ad2071a115cd67038d07b611581ed085e43da0f6c1ed21fd08ae1158431085e43d2218c1ed21f9065e0cb90b9086242ba0cbc197218510ee21d90b7086242b221dc197218110b621690b5086242aa216c197217d107e20f8433207d107e19e904c845308a4219903c84530cf48254225844a10cc81c4225867a411a111c223044a109c7b14225886e3dc2111c4351efd082e1058223084e3d82111c4371edd082e21a8f7c8413082410584271ebd082e21b8f6c841310d47bd4203840608242138f5c841310dc7b54203886a3de20dec1bd0406119c794420388723cda100c2290402119c793420188723cd20f8c22503e2119c79241f188723cca0f1c22303c6119c79141e388723cc20eec1dd041602dc71b820283bb06a473141db83b6082410081f11c69076e0d48e60838f078c20f842d03ba071c0ed843a84f742c42cd90b282cb2c043ad88470a0d001e003827a80b730ac6168c550ac2159c0d6805a8283063c0d0816502810f3e7fc8ffb079e114227bc001130e256c49b44039026100a224cc5512061122220cbdb18b22f845ee844109ed160e2f78446882b000420a4353831e0d4a2bfc18d012601e216bc00105ba129c16b431f831a01f41d080788013002418f42a3980630241518c52839b0734627431b97b62bfc5e3423b831e08ea0f2c16f02e6079418d457d881632dc206457b881e31f42044579957233a4560457598a221b466f886a86432c1419040ad832202b22b7c86918a1156e4338c508aab1f3c62743dd87ba315a2a9c001126d15465928c588a97066460e4547833618e2078c0f11899151646a8c548a8328d462b453d9462315a147cae5051d14ee00082d683af025c0eb45399466) (q (ReplayFast.packedGroup 6 0x10221efcc5707ca31ec1ef47bf832a31923ddc7bb18b11e2e3c58c4c8f7b1d4400181868f77154467784f08a1f000c212818682bb2f74276406182ba143c03085148f7304f440547b792be154a3dacaff0f611ece59c8b2c8f63260c32244e398aa210c47184e28e8b31640c286310e891ebe0c2826d12be260c2a947ad95f2300c5e847ab88ae3eca1a4c9bf069205c40c446798e0219e2109c21318a51c2e47d870a8f530e6c06084810e911dfe246809508091c0e34d872a8db3046c08e8c628daf0e74184863a8cbb240c32e41ef81260c7a08fc1b503de047c6fb43db98ae0f6c66083dc8d4b2b9c3838ab685871c1c1614613971e276c371427b8c2609ec381461398b209ec84086130efe1a922ddc27b0db111ce13d85ba886711cc36b81bb038e1b4c21990788c0711cc30142258dae11cc112442d84f610b219ec473067917060dd85c0886b1b4c21a41e383761b4c0e381e31f3d0826369820884171b4c10545d38da6174a0dfc1bb037d02de0dd80b6884f071c36981bb084e3fa2101c1bb0da6071c10145a3838e06ec36985a28863071c36981bb0861087e0e381bb0da6087c7e241a9838e06ec0d442bd838e06ec15e8efc840f06ec0e3820683ff06ec0e381fe83df06ec0e381ee836b06ec0e381b4843b002c10e461584f618520cbc27b032d16fe13d85be887709ec21d46078dae181a302c6d70c0908a62398228883f11cc810841e8bf31b5c82c44898dae416a175c94d05d6315a15cc5f90b2a122415c8619092d1e9e0b4850e8f4b1c0450c8ab68347060c0e883090809067e0cf81a3030511362268c548f23315c0c28791127e0e623d1c1ab035a060a3d0c5631942159a3ccc4611d6a3afa3cbc8b1115a06223cac95b0dd11e4e29e8d090a711e465048a0b03091e3e2d081a70ab91e3634d8b95139109160e282448f17020c628431598ae118c18a47899206203a3c3caf90c8614023c2c631030a250c59647838c621da40c2478198aa069415282848eff4244849839320ea41f23bed0870ea242223bdcc55054e02cc1414779838e06ec0ff84c906d91dde2af8ccd0ac11dd656f8ac28d132b2455c41b18d1219ec0d847719086314c10982a5050d1dbe4be898103091da662c8bd912860e52005c1bb1cd21da400546d7a09e12ec82841bb989e06ec62846d38da61b5c62b447388e631323b5d0ef03d91da60df80b68d2b1c1434a86508ecf1324735475b86161d562cb85108ea70a5411584ec808b011401785088ea32dd45b9818888d711ac2388c628e9f11dc22c474d95de2b8c207465f8cbe316208fce0d023e382a30bcc4d0a4a148c1df8235005e185a3a5cc59128e26fc0b984ea8e93118c22c474798b21d843a2c94107291cb6380870503091afe35f8c5681771cb405d87268e8705c40af853c808700bc02185088c933164628809d01421d84324814b07dd1d065c185768e7b313c5c0876305b115de2bb8c588adf0b7c39d414389da050c2b7473b860e14ea39bc8130ee6201a39ac13d100d1ab61df82c6810f021c35647338e6e1cd463246b782061ada35ec2690d791c961348189128e26fa391c16d03a51aee35d89be8e43166c4e646df93ba1b7a1c4c389030d1c7e2f885c68e33313c409875d039a335c2aa471782061c4c2ad47158ad6318a355cc55054a1aaa389c10702261ca2387cbdd0add1c3640981888e1720544044703a102184c35283112121042e49d85528207042c08187288dff058429282c68dfb3fb4801455b98a2156c676856e836b379c0da46fb89be1462359c1c101d908ae3598c50838f08ac0e081c68df33e247ce40f1a10e2dd4844402b81e200ac076442b9ff210ac7fd46f78bfa0c2c2028cc308211bd628a8cb50a311bce6288c4f052a1ac43ae814709e91bc6834907c8ddf0ab414045e582da2d5c18685e4871b3fe41c68ffa821b04cc08685388ddb31443ae88e907dd043e1af810f07311bae18485108dd324fc2a945e58bca148428a46e5841a083c0c14089811202b2371c9cd1a1e273a370c69113991b7e3408b890d151b7674788211d211b6683a83110c1241fc84886a48daf3d1c1758f4888e7408c23990248da73d1c4a68f488d47148435146d192962cb2367cee1115a3b8a365c293051a318a362c7530a0d1b06577869104e11afe4a289bf02e20d7a35ec18907f2251435dccd713791ae6577869b13991ade08485388d6b204c4078807033a0bf2359c763189d0fb6627829507da3142358cc51052a0fbc3ae8c4e825b38347058127025a061a0a2c14507dd16962d284968d5f3fc480346ad80f6142a355c1a505910bc615382f08d5309a40c4895513a5035e27980d709e91a9e67683c88d4b185421d82f90b7a077419382048d47147c63146a1817e036c394469f8f361e7c0c246979d7e3b52346c9dd0136027417d8693139a2e6c2b38c4f17120fda345c9b91a1226ea343c5990ced0d7634d835c8d0b1b2451c4683827215d22c9c51f0b26146233ec94b069326dc06c89be84c7315c131824b0d920d2233cc6db09d119de0d2855c8ceb3154146829d0505125662985fd02d61252339c18902e6057c27543c597e20f1462b467198ae1b24326466f89da04341f7466d98b2190c324466b98b2313c3b18b850a0116a613885a88cd3195c202466791c60d8a332c59b0ac1) (ReplayFast.packedGroup 6 0x1d42013c02706f5236614b8c5691af2f6c62848d590ea144a469c5fd0f85234634d81050241233626d831891932bbc5718406918f0c24204470395ce1c0a461c105110520964a588948fd7280c41246f58fd63e52230d0d70bfe43620fbcedb08c107d60b685ff16aa1bd20a5c1f503ee034a0a2c14b0289230612a8c52917b3a941098ea68f333b3476c879891772a94548835e91731f1c83f48b7930e26240c245898b1210d203cc093074201e245ac183077a08cc2bf48a989661e8c2af440f98b22d7c3dd440d881a320420748a39dc2094477148a18426341c62a86290f01227e62a86250f0122763a08560913712ac30e81f8875706141d58552823f047c436cdd10e12374a2d3cec11daa21b2109c2130b4e315244ccae713a9217e04a885e912f0cf47d0453d8306024c20243d598ae0f5468c853c912b315c564835e8d2b261434a4727953e2abc393412f8db204bc395477f861617f43bf4893812a08a220ecfb7083a3ea47d588711f1227943e486d383e23bac7804437873a060a114c4051982101a0e3c6c9031106ee303822903761b4c0e38437203107c630381f08447181c11144358c0e10d2100c6070401171630385c4837b181c0de42038c0e080a2d1c6070b45087e303821e91230c2c17d488f98ae2f741cc488d98ae061c14b82e307c5222e2fe8c5287830f041068c529113023420447218b2e1c82124c7970491221e34e805115ce2732442cc55054a0b22441cae70241220662a861f0f010e8e1d18a0718ad21fe422816f0296062228ec16b0a3921f613886930c9521ee5ee89fd179121e619d85a106a11dae7ec8ff30be62004304861505f21dac19385bd0876424483f87c71022401c315887789263f92345c42b071a000c1df43f984d20fe4340868a90eb14d429b818690e71e5c628478198aa1e0464286aa8d9f1b3c62848719f5227ac7d5486d9dda3ad42c3486ba0be41a242dc7410ae613aa3dec5370f79052606b814909e90e26571885a81533ea47d580a90711216e3968185130a2afa2aac55519ae13d23b2c76518a108ee11d885b0a0d13b662886c7109213b2434c9550e19197661588430cb91ef629a87bc90cf1d542cb805d0a35218e2cb851c90c31cb436d872690bf0a9c11f485b82da1d5242bc81309fd1f0e0b587c28fb730ac3ed48559092070a429c847109206121d4cfa907523eaa236c47508d9181e78788371e1902de30380b710a23a1205bc0b71d3921467478e91194a39f2427cfc11f7e0e8c5038c568e7f31643b1894b0e7313ac6908394826f1ce439f818881ff166c2ae40eb81fe04dc0c24057810203ac02b83e2908b31642a88d0b0a01169e4228c50836706cc2d3830b198e144a426d00710221f1a425c1c50d3620221a7cc55069e0a02178c2f118a92106801900509263f942d6483f989e204c3af84f483f70e8c5018c5683ef07dc0fd8296907b283c5718ab68b87170c76c8ecc907731645ed839490730e8c1cd84d68cd331445ed866e802f004400b81d1060a120420246058c5230ac13f46038bea19a2244c6030911107e20f84888413107c30241f183e20822303c0b71d3d1226244860688a31224837422584523ffc80c4223844a1b4c0e381bb08a1082e10586d304463e4a2fcc20b1f1d0cf61058f8c84530cf42fc40d1a03a08a2067c0cf01a120de62788ed18a118be0a6862e8f0b2f643c2467398a231646278763170a19bc27a83ef01ba051c3394807813a201a044c02101111f3e26d818309661f3a3c3c78718b11e0e3c18c588c7b18f4628467993f21b1c33c456f866e0e942b746958f3e1a5214ac295045613d241acb9b0946159a3cac97d0f2920ce14a822b09e51ae624086b88d831204360466b8ae619aa333c66718a918de509862e897b129c184863683f30cc40fc44438be2110a16dc4bd05b51b5e19784b70dad1ed650886788a67285c3da449f8cfe127a09dd087211204ec2994831895a0e7416f84148fab1f5462a47938f26315a417c20f019e0ecc2bf43f3894e0ebc18483f28a8717042a1482d854e314a414cc03179d209e62c8bd902dd20965ee8bca904712dc25c81829043300c13740c3957e0e2c14080c31899207e11e881d8ae6157a408d01b0451201634d8804900f201c62c480d80a21422068c0d10305201e32187610aa11b163b686c49007084438f40c5818a03240c148018c0618123fed0030ff717e480b833c8ff32dac84444879592121a386c8170e1905260a481888feb008400f812d18991fb67d489df1f551fae7d48cbf1f5516c62d8822486ef26141bb47e995ce1f9e34d89cc8c47188c6178c548fcb2b9c39343c5878a3142095c6a3024a04ac1df47e18b32145c65b87c0823f31346f3811e849f0dfc1278c62811308d404440698a2201a428c47dd98b21d7c1ca43ab941a28440c242db87560b6c192873a83e706b4006833300661f2a08dc11b023a07cc11a47db8e0e1f4a38ac5710e291f666288bdd0d920f4a3ebc39f0bea0e5a3eac285190a0b223e9ca0f15c6135a3e7c305073a18da344ca030d111f3625b86388f97060c1de85088a6714cc631449f8f3e127a1e0cc530bfa0f02161c2c318a91f2677087971dc51d963b28c4e81230244285446d88da318a3e3c48920d91f160b486f48f87166428847c18b3214621f2c40b1966)))) (q (q (ReplayFast.packedGroup 6 0x106404581170159267634d87e49327047c2e08e85121e169a4c7c309096e234a4c2cc4f0f3a1c624c0c78b00fa1e4a4bdcb3d20e925e62c785608c5b1dbc31649779d9a091a4bac4a30b3215924b9cf8111d9193e62b8a050c9d11a62348c4c8c8b256c32240638992313a02ec06300ba09021d1c3a3073615e24b8c213110a314a4b7cc55019e1b94442496d93b62e3c4e745418796150239fc73f18b124c65c0893092d7314c0b581e092d32b241bb8578816302c42844337875e0cda4b3c3410bd125965c0878288471b1c211496393f22f8c52e882492bf205c27f47dd97ba098a1a4c94b17b224c41a4867f0c621f721bcca5d06f11cfe5f6873e828f31443ae84f5028e15d2165cb810ec60b2a39fcc5917021cfa4aecbdd0a8920ae62c8b810eb22c0416547c182d61f022b4c1a50c4a15a2047c2b5011d0de652c824b0d020de22a5c9f90d09029e57388b7014d15062a58c64834f098c12585408343069c0d044a190560aaa08ec11d09410f2684c843a86f30de41e447f98ff2421a0d8c1b10309254e2f7875a92172d6c5ae890a929f2b241bb8abe929b150c264890e929309b43db41a18342060a49ec48108b124ee255856689df210c47184ee8d832774360479596061e522a2cbcb1a4a2f1a277c54519ce13ba0f1c1e31219237e19e88de9267047c4994939809a045249bcfb70bcd24d618689c89267150c4874931929626da47cc94b13810cde19b88f891db3e5422b88f2909b0cc44764607a0c231642f58ff31002181a0fec69b0fc907b60fe81ec8c4f24fc3134607909a181a1b4cc2b06d10d76575835c925f2584575878c925b1a6c08243d984d20f621f0c78b07c1042608481030f2524ae087834906bd0da638383689253400c06848c392062b9c461492795ce1e32492c5f91f411ec680280d08b930eec2e4468594be1a12354c2690d521a4c37146478c8e1ec40c242058e122b9c55f41dd83ba081209bce0d026e382a490c1b508cd237e7d088dd9f6e142a438c90d11c221c42c887c90b11236e7f99006912b10e422b890c8c5f2b2444a854199be15022e2d0870f7a422202bcc4d00ae315a0a8c151142618ba0f9c011001e07ca105c5c5041506f60de820a8ba717142e942f9837a174a0fec2f903f9077617c81dc8bcf236c2f3470f91b63f7a285c8db1fb902de05b88de84033c1c100431f9d362372041cc510a160c7c041870f18ad22d637288b48083340c020410d821a315a23fc47f18ad11362268c54905b210c41648f591ea313a47bc8f718ad18b64fd862c8cbb1c1c32e4807897618a42b246c58142201a341c4190bfa0e6c240808d061610422b7c2a51095022600f8088897b1e6c36244a7894e15ba0a7c39d097903ae3b2814e815702ac0754435924210d2002ce0d1c16001409642bd827a1a0a123c2bd086900f611f803d048d169e76685a69247277434989d486db0db42c249219d6a0af248fc85310f5247636d83168dfb1bf406848e19f6a238231ecc5102ce01040a1863c9237084c24a473b8bfa0c2c240873b066e14f21b2c36506b1246640887fb083e09ea473c2690fd1064e7068e0b032604b223fc94514f622521ccc3c50ba20e62002c005026d0a6662a87d5053202f40dc43eb9dc20fac77142519dc23b8c12888e684ab3b8477187c904aa094423f491788a241fa48ac95b0f19239618682288f571eac47044299ff23fec210c4210852318a0b9c17311c904a6094812a92273c1410046b7952a1ada487ce9911b914f60e8853c8e770c2c0e8873b0a7924367d988e08327064c09b490b8392190a1bec46706d90c8e5648578818f0df41914091818e0242484c36d1d8112661b68586864f126419349079f163e72482c7fb1f12400c7ce89019fda23fe7d988e11fb107c678081f091fb0db47608ed491f30c1429d48f792962f64087437ba10e0dec84448f590261d7c27f43d1876e1f3213cc3d104f117262e4818289cf2fac5f38c64889b240c2268d0109cd168e2d1821f0b560e147c048f38b2216aa478c15902a60d7a086cc510d9204342ad442398a22fb421148ef9dc22304771482d98aa084c41682c88c7b18f40c440cd854e0334164485f90be314a085c951021523b61d88465016918b64a1862c91cf23040c344259ff210947fd450f9ff23fec215850f071923960ad884e8f73051c3dc48bd928618da300c6010be22f3a39ac1470e6921f60b3810d03110f661ec81888083211c4248790805f00bc020486d8b4616aa435c26910f9213e4e78cdb13a51dae4fc8adf157d172611984148b7b16f419345bb8b921734631446188c21daa13dc46108a209ec2dd886a8377213c45e886d0375088e427886d117a088a3bcc8bd10da1de2303c4610b7510ce427886d117a181c21945ab909e16aa0f1c8bd10da181c0f145e7909e179a1a0c84f0681109e427886d117a181c213420390da22f410145a390da22f42d14431909e22f44368607086106a643681a8857b21b445e82bc840f21b445e820683ff21b40ff41b590da06d21b6c8bd06d9087645e821c801722f40058eb31d910be623082f8864f118419348e1909e3f2246fc8bd1d61237645e8eae91b7213c7e543d992ae192c66d89ce84f30f6413c82e6808301042844751906e0d3a10fc8bd109e21b410185ab0dea087a1bdc8750322) (q (ReplayFast.packedGroup 6 0xcec2ae44f189e233c4282487991460012344c69b118514c62e88266894309b4344429f853e1282295c30d008d046e08d852b0a621b62395c8b715be272209cc1390e5521c60ce855c8e5704f41f74105820a1cac06d818890d70ef41a7457b84a615ea432c1630a3119167ce890d0c8a3eaa071c8ef01c50afe2b982be834717f40d1484b8b16147c02348298e5a0ddc55d4825930e0b4a2c1c597096a160a133c5ef04cd202e0d288788ff7024c4b547b78cfe24c23d6c5731275038e3e48c530006228c0c340df81c6037c1ed424189b615720cfc0bd0066067a01dc03b00aa09023caca0f0d11151e1498546875706144ac83aa843718c45ed821a8ad30cc42b4479197021a923c7c48f09611de64ee82708edf17fc13746e193ba1b82374c30d11211ab625186ac8d9b214c32046c3812e090a355c76f0dd104a609481888d4b1eb462c4689980620a46818bc48c8b243443889e51f5107be0f787ce8c5f01dc03a872d093e313a30cc7fb0696400a301cc550dca1e02280c50118b115f619f878e8af7166425a85648a7b12e42ae42b5856a014c0f444978c32120c24b45178d861b3427444ef861616d21f2c779189d07ee00f801903f6280c46c83e4897f028c050813688ab2ce459982d088a7094c1cb444f816e06fc734437986f2313a222c3770af5069e0d38c56882b26dc62a419f8022067a103c2070d49051e0a38c4e881b02144a4417182e23162202cc2b0d110ee657d864485372bec3db428989de3152102c0c1040909de4128c56842b12fc10a87a684372f3468e8bc68117020404540878772086c05c808683bf0edc20a41af92c6315a0bcca090f2905364a68c4e80cf05b40ef880a80cb0194033851081db070407640fd98aa1b9435540ab8bfa0e0a020c9c708aa114c1a2834313a61b94355833b13161a6c573804101fa313403b808515ce1a6c05583450686274c372898b029a0c3432d85330536316456484a318ae01e4202414d942e01dc0428ae70d3602ac4e9834506861114229844f08aa262c0a6865b0a660a6c62c8ac90946315c2da80790c6503f607e80410bfa115422983450686274c222844f061a05e40d587a30a7a283c51f89c1189905e61868ae70d361b944db82c9038a27144ce40fd92da0b442628b9913ae277407e89dd13ae2764573869b0dca1aac0d787a3189e063441786950af61e2c0bc878b038a23ec141883718a21d5c429827682f30a241538179020a1db40c44289850620dc20640fd936e0b241a781c5133a04140c48517106e063407080fd0c6612e43d387650511145e6278ae70d361a5434f81850eda05e2206cc510eae214c1444277879621920bcc1c5054e041428b40418156274c1a28343088a114c227845515321c043828aad189a010414d830d029901066268c4f155a1c143808a990d36115422983450686274c37286ab088a113c396869f031e18cc049882f03de1e2c6288c570082223c3ab819b17ba05742ad8945021a14e441b88e902f21c3414181c51096194c5cc82ab04ee29dc2be414d829a256437286750bfa103429e81ab097216d41a7858b052631442ca80d30842130e3178c5685370264573869b068a0d0c4e986e508aa262c32d853318b2128c14d84058c661e8c0b487a7079b126c17bc4d3058d0a6e41781ef0f16314462b8bdd0f2102ae4e9833b068a0d0c2228453089e11544c5835d015617d419d83450686274c372844508a6113c22a898b05360cec1a28343088a262c261853d061a249a14dc5c705361e8c627818d012620bc20583cd18ae280c3ca883b18a10a6e37282c9038a1a6c573878d061a256c29e8603031e1cb2055c69b15ce1e34186895b13c2071420286e50d562e5434d8ae70f1a256c4f081c5054e0a6c2ff886b0e021c145568ab501560bda435c10510d61cdc627429b95ce220c14d872d0209101629e8405031e1cb432b49e18dca0b243d18c4f031a20ec62849d393a631546158c4f09c631424e9c70718a9271e628865d189d271632b8a530809270641780791302315c5ee8c508cdb316457c8bdb0cd926f62b987a0937715cc4544357978e12ec1ab475f95f220a21adc1a106b5145e38681d282571e8c2ae4059895a207a023c51b192a145a01bc047006e090201fc059007e0902094c75f0f0d048e095812902460efa1eecc5708c601f41ee49b7854e1b9416442d786120b5a4d7caef0902135a4d5cc590ec62f6c0b7450197b62f220b8c76317b614020acc15902e2272a4c9c5670f4223de6178c5488773fcc2f988010c1218540f685bd0876424483f87c710220d2c8034423884631422bbcb850aed239e3a0855e8f8b25fc473437d9cfa313c73484c906f90e262f887c480e701dc039807507111ede4a087b690771a5419081848f5f084c108826e8c373154421861a8d4b264c0f8434998ae2b2462c8bd91702209447b834885a72b7c1694623a00a1fea0aec15d18a1094e628861f18aa1874311884312fe1a9450b82528f5b1d8c41d4659941e1eba224cbdb0c622f42129cae70f4a1122126cbdb0cb10226044824d04a6318a32cca0f0f59112662a86590891269e41b88e30d660ef462a49a38cde05140c4499f98a22fb427686308ca3230404444c192fe0fe220ac4c10829067e0cf880c8af70614396865088330e74184857a8117) (ReplayFast.packedGroup 6 0x165c84c842b20ea0f44862822086bf0dbc3d042219d9a1fb424c88dd0b1222547ec8461185a181a045c5fd036639f4005844f0b8600642cb830104a2012c807909908560c2c251888d09de1d6c18890750442083c1088ecd0116136c862892718ae3f3c3d089130ae613541058f81189e39a41c09061067a13241da8ebf06820db424c86d30b123e2444a879108723f6428586070c5211820c8c08107b5012e24085fd03661a6c251875b02da012c46a8c5504f61e243418c57011a06441858c4f0e1a205c40989450722280c564835f17ba314246ac33b0616128c44685970c4a20bc3d0850509a20cdc3d1404b89020234251830b0bfa012c208890f0c4a2352487cc4f18aa197462848d582621412428c82f0f451d9e48487670a85202e59e88d4863f1894405411f823e243c18f8851076924d675a81f11d9a1262207cc59128e103a499ce6903691d5656d8ac715850c1e25b83070ea922362cb80468da32e043684487890e26bc446449d893a1c32453c71d0f3121963c583d287a30f44095484d876a12623e8c94b159226fa387cadf1422295a354cadf14222ada344cadf0d5118b631681848a531c1c34441b5836a243c18f88511241145e1ce8e85063e14ec73589208703313c73484c91265087610e85168267161c38e85c30f322532089c8a7022604cc4578c65070214a2285cfb90a1517e67dc870e8bcf3ee42f345ab9f6e1c3a101c2030b5511762fc845c8f2317e47d1433d867a11723c7c33d1f450806776820083e33bb40f8444f889e3b0a3bcc44f1d89002e227800a816f02dc761471d816e3b122c3c0b700150f961f285868a870f94760411f823e150a2e0c11f0b8106d60da85428d571d042cd85668d2702843e84661997a19820c0c625026224f20bec71b0d361c74090417b82fa05ec0c082e712fe1aea313c621126917963498844883b026420e405d98a6017443243ab916e0eaa298c0990d55119e19d85e486571c0423340238736008a17fca0f0ef10bbe1cf853085630ac43c741fb8f2231620cfc32b033d032650781fa80ef01dc177402f81920ccc0d6802e80270ecc009401d85fe00721dcc97d0771169e04e85a689e726cc4d884f281f3315c34a80f90c4e061214dc983141a0a6a3bac97f0ee91f46386875d0fa1187630e884c8d0f12ec34345178b86145a4a4c091069906f6199832f0dc90536627865d023e170405b8ef9129206f448985c1016e3ad47618799029a39a24a6c9130379145e28b81bc873b06d42e041b382d606ca07bc117010203da182c39d0609252600585c31d6a3b0a180c4a3060124d61d888028aab155462746618cc21c7a011c4630045223e363863c824f049c08b891c90f3214c33c440d8f461f52177c09905de1032133c3b104cd1b3e3c5807d111e3142123c589048e1b1636788788cdb31645ed8af90cda062468586c48d5325fc35447d784a61f5a476c97f142e0ee2095c61f0255238612984b50b8d164648688e10dea1642439c1ad06c11d6600087a28d2731643ac87bb12820612325c26904e22e54349864a869b2b9c1a64091932226844e64015861a256c4694013802a004c04847a9896a254a3b2c343029d14960b185250a291ce6411875a8bcb18943d445dd906e238c14145db83ba18a40f645a7814a21ca024c119009204522c2c68f0a5d14ee73e84c9075d145e3cc891289e3162c2ca8c6289372b9c3d244679432145a180c3010a46011a22ec5db0bba1bd47d0441d95ce256c45b89c8879b168412043b5823e119a1becc59128e2d7c1be43af9d0a243a1bec4f118b10da662b80d307bd031e197853a816b166c4384023808202d200ec023003a031a083c10702260c5a17bc29d0552318a172c73918b109ee3ce8c4e83331a6c5768b9905a103464bf8368801f0d8c4a48c550c4a06741a7828d0526003c13d82e50b16165406880410e9d0346631894918aa313c007827b05ca16642cd84a30c4a0d8c6288199008211644bf819b15de1ae434d80d10cb50b9662a862509460104438427b929231541b18625033a0d3c149828d09461174073882f04f61a6c6288c4f0b2a162c251862518c616640cc859b0a0a25fc57387e9033603444e4427b893621c41a183450c661b940b482f70f4d03462f282ed11f62444173400f929231541b18625033a0d3c628839b18ae2f741d783b30946313c149828d106e1e7c3cd8ef9079a31441cd8c5717ba3f3c1d890c5076a0ebc1d98e69037e02dc0058eb51d86170c25186250a0a3e5484c8c4f0992003c1a2881f0aba157c473868705fa3e042c5859512fe39f422b8ac905f210a436f8e850bc218f435f890f06821b2436387c90f323afc17281851226047c0e0833d06fa1f2c7d085850b4e1a7420e81f105a6142c7c48fe50bd63fc47ce9007121a3f647f6900301a2107c13d82250b5a23b42c485871d990f360c186e502d21e9c3b2869b09da22dc1e684a30a0a17f44a6859b0946134c28a8ae712692536020855e92931e746274363818231543848c511086313c4718c5512060d8a49dcecd0869249e76c8eee91b32da45b78c64918723ec4888c64911b08a462b488998ae0a5c444888c8ef302340fd42e398a617d442f40c7852e0b8c0634305860a18ea373c5ff0bea2f32187c30f0dcd1a463488778912330ac41e45058b2e))) (q (ReplayFast.packedGroup 6 0x313c34d828304ce174462b893f1406313462885b7042e09442f7897d096a094c0008199189e0c344a88c530e1a003c0548289101106662a9819917862eec217861b052209a413c875d18a615d41f0885100910a4635d8a8b05f50a262cd8510819b0efc0c38303008d004e14182670ba2315c49f8a0318a216dc1e2897d00022b241cc810f0f16004c1298c4f0d7609a41438c55019a314a133cc53096a189c62a8c51189e1e741448c2b18a9085e1d88251096a094c000859918a6110c10b8c5318a212d400a8c4f010a16dc2e884cf18ae31342bd8a030a62227c0d289031776186a10bc2670cc2085c1ad4287850e313a066cc4f04221e8c0668c51050f238c4c24283989a25f430e889b04a20cc412987ad0b16166c62983b1066212d41298c4d08ca0d8c007874f08b214a42418c550422200c33a85ba84ff2e043a2427b9f1610e2128cb95010a1a6c20e422798aa210c3334221874210da10fc4bb0b320e3a101cc5501661bba0f7cc55050e328414141e38bf60ac20dbc5990a3906ce4a086368353421c5b8908881eb047c29d8e6a81df0c2c2fe848d1125034673e8516819f237428586f51f3902a60b6816b015103261f2858881531c34407408b98a21974627406d8642315c5ee80f910761e2c000885080970b8419b4049906e238c13f4031838a240c16440278bea0ec420540198bfa0c2c2cb84a3109613bc4468291011600c400c84810c4a1e8418c88d50ae2134409881ad066e1cec3728183019e283c0498181082211a403680d105ee0a0c0738c4c80333134807803101160c2c251888d00320efc00185970602018c2fe875b02da06cc148884b0152315c5648a03004e02a462b8ac912fe379c0254027a132045c3d080270d361d042b884d5069a25fc0688205189e1c142bc8c2d183e3094438831900920714154823905ee09740e984910d6a048c1c88c51032a03bc40a84e7082614e2024cfcf1f023be473e800b1cd2047c3bc85c305f20ed448481f712260cf41a08c4f040a315c2fe84b10246314475a8bdd06da1afc49a80e31f121e4406488370e320122064cc5718a22f7475a8ef91f9e0a0c07a821304221e2c0868ecd218a18f42ad86bd093223a43dc8589171e0f3c0f74045835a0112054c03101160c2c251888d00320efc2cb84ef106201e41de87a3008a1f3a025c5fd036639f42468df70a2e1de4251830b0a4a165c180812d03521d9c0fb800b0b86122c23d8aef201e00c404580190152018c148888d09de15e455f838b2132045c3d08c2d0e123be47c084d109aa1c5418c82f9122639a433a81ad067a081c10782110dca3e2475a87cf218a1f343c889771f9e0fa449b8ff903dd00c61b58597094613bc04584db006202e462640318bfa06cc73e800b0616165c25184ef111a00641df808b06720cec19484db01260cfc37280311bee145c3bc85c3073a403c7c0898b0a4a02a418080630eb603241138ecd114e3b842e98c4d025a01e40db8c571f9e012c5648ef9213215e44898c2d067a0d04734892112123b543698f890f2223746f38435112a3f647f985f30406024c11988b5174e078a101d0c5043e3ad410140c98616165c25184ef111a00641df808b09b617f418580030191087e2d79009108224620f1c6f71301032619d809306720cfc37283291316313403c81b718ae012c5648579069a313c616870505060b2441b8c51033a1c645ee80498d7a1b2431e4031891a0a9c06280491899009e0188026811731543838c2b04f611346284019803231543838c2b04f61134628404b98561c1c4c58891090d006600c8c4f0cba314200cc1171f02012c84c85fd036639f400585970616128c44684ef060241d477c808b1bee145c3bc85c305f2078c26a8c4f1cd241842648921121207dc489833d019220c4110835f218a403c3fa8019062218a46f3820704a23e2475a879112ee3b343f68895043e24dc2d5836e844308843d180791899088612080791899032608b8f811df217f40d98e7d0016022c6fb85170ef2170c17c81e3189e13247348921121207dc489833d1f9e0d040258c5715920c2c251888d09aa13448079099011a165c27780c9189a0e042cb808704410e068628de7070218a44bf857887033e043fa842b040e3e243c881ef1d6a25da1b7cfdb08750d7e10887d68443136c1e841e3822e17f40458df700960c2c251888d0b2e13bc3ad83010f42136c62685fd011a03240c687a1131606cc73e85170ef23be47c090990fea0064293816d18a2021c03c8251218a315c7e78ac90af230b42b28c4f1cd206742648695124224240fb89131bce081c7c482210f223e0477c85fd036639f43fa82071f12002c28b87790b860be4490890903ee244c19e83411df2403c3fa842b0bfa06cc73e87ed1d6a23743038ecd1fb2379c0f1422182ca1d8c5c0878483df3e0444a84391fb2142c30341178946165c19489bc8117165c251848d189a02cc153808d022e04541af8ef9189a3ad42fe81b31cfa113c05982a701160e043cc89130032165c18082511d7e313c2648e69076a0db43698f811f121e4425184ef091a023408b8115009e07bc7e7821d08ba0d04185804b201e223418884d109aa088419c854f0a9a1052110cf8118ae13247e7909908560dbc04390c520c241d4110436fa0c23e042648c571f9e) (q (ReplayFast.packedGroup 6 0x17e423985db04c64234378801320bd031677c843518aa3e54062850f08f2204445c8fed0c1e088c2dd842b0de217141e4908d0bed088e77c8c550b5a089437883c908e6176c131908d09a203c42e283a911de088a2fbc47304c6176a1efc1ff07be085c77c84608aa3115c14843e788ae12720b9c34b0ac1054e0b983e70aa2054c42742d7876e0b5a247c5f310210aee15d85f7091d065e84981968793424c1e4441da12210722fcd091079117ae835907c8bd33e2c3c84495a1321252239d09908e512a649b84a88bcf179c2544341868212a22f1c9370bd1168e2f385e88b2324dc2f545618bce17aa0fbc90903ed157e2c885f88a1f16447ed449d921a3f6a1d9c78b00fa057462b43678976157a1aac5a3070109462f18c508417082c218421d843a10c20b0cbd317ea2f42062cf95086a0942054c8530979013e4c388bc805b205440c849c803f228c2874017812a17f4312877f002e0ecc1948597091a1e8c29e8561018a060c027802d06aa0d9a00dc01f00360584054414198a60a940b585fd0b3215cc25183a10f420504199823d0dca1fea30ac599034a128c1c743918722314a110c5fd012a0134110445382a6114a305cbdb0c6209ba303c915107517ee57c88208be73f941a586ae8bdb17b45e245ef869624a22f6cd23179512462488ed48bc71d8439a83ee867f17f419f84db02d21ce22efc9730b75172e2e585df11c1175e7f2834b0df9173611388528b870e4c62c45bf88f220421b1c5cb06c516f6188905e8b7716bc30c44798696236a15bc59f056d117e116845f08b1116e23c845a8b6f18a447b45ab8b4206942d544279fda115c47f41bb8376109c7e7834b044916ce05b84968b631e8c2d5c4db06a1116e22d84588b4b1b5418b438b9cfa313c73484c910990c3e1c58fd883af0c3c0eb4587972a1cda2bdc3c309e21e8229ec1ab0a79133e83584ce87033e541c04577899a183c1c990748ae31d943d140f58b8203d218dca17063515a63bc87988443060c11088c687330e640c1403f8e5a1f9201dc1a10bb500de01b803f0075158e36d85428aa7315410688848a9f1cb441e44f988c213e462945478b9a151a2a6c56d12f1150e38088548a732f045dd8b0115fe1cb455b4531877a01120e4c1c9031114a6734811e8a4b065413a424d90a6093228bc757028d142e33f883289f33154108888089d31c0435441b18e5a06c206ec2190ab5036606c80dc891f123c2d244418ae611021efc1b51cd10de60e084f885bf0b7c1ef429f989e0de43ae829f0aa9139e0d081dc898341a426044319f2a115c2f043e9945228ac1f441bb886240140dd4225a0060892219c433211d13462d9908e88a3114430544cf88a24202266c7c70c1513063e3908089633fcc80444a99fe217b2252cff12011125e2c385c28017002c2e14495a18a185220ed0c50b7d068686285bc80231e2c274400d802200340d08665110e14221d8c6e307610e962ff880a86b7029434942b78bf60ada193c32718a105fe1ad8c5682f705fc0bd4085810a1072195c0850a610bbe30882ee84cf0e941334045867e0112192c84906550c161928304833f00340cf4491823e150a21dc4a30b3210ea245c30d0a290c0632183010311121e1a085ea85873b8477188ef058511ee57589d0828f035c3378147031111c6340887e83531fe40d487bf027511a62bb856281bb037427c44618cba313a229c9cb1a2e273a226c7410ac9110e2b5858f0ac9078e2cf81e285df15c42eb84710a8d06e60dc82ee887715cc2b444398ae61d042054437873601043a442b7856e125a217cb53169a27220dbc4a30bfa0c0c29181b6885b316457c81fb1336263413844138016170c75a844e865b0cb42d6436d8ff206a40e4836c88233e047ca845711bd102e56484c087d309e435d43db885216c2002d087211203c429b800487b31b140ff43d19d9a3e547f2821709323e243228f9d0bf23fc431543cf9dc23b8c1be88b107b10dbe7ca892506dd0ac631082b0876309c44e78aef11c90e8626686fa873312a437543918dca12521c5cf8b1f3a1eaa1c0c45710d90df677185a71dc10dbe22b88dc817f157444e835109760df2044c081011102be05f80af13690db684390890ff21df45b8873286d719540c442479bce0ed46268499048d0d8e2f185c686b71b1c4ff8792866f21140b789a2865b10d44b94327915a1d741e942b1894a0ac2180c94716590b862c88fd8842f3b3410b42c998b22fb44a187ba827304e433781888403242410042c391621712158c3a70ba2200a148c90d0bf1042662b89fd0211099e196863a84033b3476a826704010a26031893482273b3408940cf9f12033a10bc909042d0a0e484836c819f1e4406741139d6a1a5c08942679d6a1262089c93500c502b613c81128077314c04688c1007602b2131c327213210b2129c09d0142029433641b392fa06ca128c45711e501de4c1893f00ed089e49f8658842f3b5449a419993f2098a087c1ad18aa06740878c2b0585043e0d68c55189e238c628408f811e314a084c7dd18ad02a62cc86ac81333e243c74013873e114a007c25304ce0f142db85d118ae3134501893f00261a6c627800f0002021404c81c512061f5462a8c5310a21e2c07c400f801e0424545810e801f313c6268c51001e03043848226801f) (ReplayFast.packedGroup 6 0x2c41ae411597b617ea06fc4b301bd02c66298025009a0c8427c8a0f180601e40118ae301621e54581872d09ad02c605981a509f2118431488a10aa602c42d584bb0a0103f606983e281bf154c40f4025809a00945ca84f901fa314c04a8bdb15f21d8c19080b303362e044bf88ed01be25fc0268b9509f2314c5ed8af9034a11843148d1f184a22841018bc907da17fc13c83b10fe21f8c14a40df81be2e040d288490ee2045442940df8a8a09bc37380df05821a6424f83b11536266c22a8b2c822b1a7c28540df92fe066c5ca83210a8a0a2c13786e705822ff434c849f0cfe0ec454682f513b209e413a83ee804718940114025809a03f46298af90642009423084f917b6069402986291142080c41b82a280a72f6c3b1869517020b043228744804b0ab4059805301fa314c04a848d022a01e401281a503c6131c25784cb0966136c06f880c83c70134629846108ce0c840588629029503f6026832118b203f42d084671062314c03c81e3199212bc26d805b0295078e2308c5301fa119c0268321016218a40a5c69505822e544bf8ae70d360cdc2bc8b0312b613dc4cb89d4823b256c44c40fd98b2128c23084f9004a3f440268c5301fa18943148321023725fc5738915066d03f675a807918b202cc0d28ef90406154c2218e69103e06fc7c080b7023e1e6448984110be6008c80790611fca0d2c0df85b305f23e5422b85e112ce20041468c5905de078c0698079012a0ab411080fd06fe02ac76640fd81661b6437b86ca8157115c7ca900f023e204434b842b09cd0136627804c811326cc4ca8ac0809b13e40558a0f009a02cc23080fd0976128c0fd8c5912822f6c629808903161b344298629056a2f2207ecc5301960132058c0b3055a06943ea8553041e0f32055c04d01de314a047c0cf05761b4a026cc4f009902260b584bb096e208c37280fd011e18a4300404d98a605ac4c784f91236166405982ad034a1184026816b03c6246c05988370526022414682930bfa05ac0f184a30b26234c3f080d3061a1484351846b08fa047434d89df0989022662c8bdb0ea61cf4151878b038219fc25d863116020b043f080e9023603cc56784630699013610181ef0c4a18a430886e50316013457381e9103602c40f181a50b3205ac156804d03d2052c04a85fd0166128c37f80ab0b261f8411a811508fa022430b40b198b21d8c5c0831b06f2156432080b11432070419c437992fe234c186869b09360cdc16886310d3e1ffc1a943398d3e13fa19bc97f09361a540c242bb823e1a5a151cc590ec61cf45c08681066d009627c8025054618a43128c4f06420aea053c72d014d0aee5018bdd0a8a21244b442a398a6008c0128a03189e0c845648179038f1cb41a64025804a0de42cc84f901660ab40d284610faa25c40e382b510f612ec33b857d06721b9462941c788c2069405982ad04060a4c27c89710faa16646278bdd057611840d28203106e02cc15689710faa1664629820f038e12ec251882318b2062c211882b0c59071e5ff8adf17ba069433b838f0aca0a8c4c586df061a0bec0cd827913ae1ac40e3855a857721ec3f584bb100e307c6128677071e1d044c586ef18a63164106820f02d6166415d80950bfa234c1cc87e102360ffc49c402589f22f74501891b004a2b2450186290c4a1baa012c391189e10642ff81a508c2080c48d8bdd175a00942518c590ea628ac0fd44199592069427c891b17ba280c1ab898b0af2010462943918fd62f2425d802511150de631486250dc50ad60298461034a080c41b82ad0faa166462785ff18a60834107816b0b56136c15a830718b222743e5881b0ec60de21c1c03b0df21872012cc25183e11840d28203051a0a4c15d80b3055a246c2cc8bdd0cee0e3c2b2898b0e821bbc62c83830dfe110c11a80d30832314c1c887c1012a009435186f788fa0452377c3ed04f21f42375c97f0af11b8e56482f2899b24a42664683902216ec34146c582e6200447f85bf007512567ca830f120e11e40b984948d7f212450a8bc888a33e5414486f908a11ad623c849590021252266c209007722e4266803a8d53241c0f6c34b1fca0a442f98811083e23fc0f646939f2a249430d4645909218fa2dec8010b79125630484948b87204434144e78982139a2dec6090be6125624a88110c8a176a0f6cfed0ffa19842db81ec88a3115c47f441d88a200ee2fc841d0075139e27383110b8507b648b860f092a16f40f6400d86b2277c0064683883e1982333cbfd0011199614588c283433f4462b81f106de17cc1048609092a07740d085f91172175c18785891dc23b8c1be88b10f89139e22884e68cc3245c307849503ba16f60d085f9079216f437846458c8a0682273c4950bf2139a1aaceb506aa3142268d08d0b7a134232ccb950fd1191645c85f886ab018c1aa400b8a52002a31ec62b001518ee227800a8c6f1de400545298a521de2315c9330ef1189e14189348bdf3f941a5861a8b5f16bc23c85ee8c433ad42d9461d8522123a30dc4570bc518667ca89070aa1093614d824c87eb19a44d180d907e9179e1a080cf00c6085a170c27b05c115862b088770bcd17de7f68589061d0d567f287fd0c463fe47fd84250b5a29ec071835488571b4c482430f9f2a0c3a111c8ab16ca14320e7c40319b2073a009c5bb122e))))) (q (q (q (ReplayFast.packedGroup 6 0x945ed8763170225fc00e8043189e009400e801b12fe2e043b18bdb08c203040d2862512e2166454b80368087314c1a78041106e0fc433b83570cd212ec5478042803b006c3128599034a0d443b283450039010e3248202806f314c1a78041106e0fc433b8669059a12ec238402588c2006c3128599034a31641a88343068a180c629401d8c4a11843018c5280370694629801d054a05ac2fe8079004a04a434d8ae7131e006c0a0846f006e313c3b18bdb0b3225fc02884c50b520c3425d84b91046144c42283bd047a00cc29a85370086198c0c340519336045458081fa804b00dc2308ef9004a37dc1ce8e69036a1c743cc8913026601941a58fe500363b34629900f003a41d427c8f81067a01a400d8c4f170200dc3b1801d18a617f403c816b054a16640d284f90032032c19f873900a212ec05e81e90a12014c40d81c1068d01a67ca8ae70d36115c4bf88971bce030c2f18fd103da104437c85f31022107c03484a320be03f4161803a80d339a42fe816b0b3201a42d489d700c6064c1ef4037803a314c0b585fd054a228400d8c4f08c218a40d2898f0c0602f41a783f1006e1d8c41b8669184a307c5ed859902ba0064096415d95ce1a6c4bf8279098a16a418684bb0946144c3de8844822728ac7e8406588c2006c627876309f22f6c62981a51702066c089814b0c523094450812d0f0208344bf85fd00ca12ec25b83bd069e20dc1514065834a007434d84610f0208340b585990cee01943e183bd061a0d3c23d827907e1052e5ed87d30e0a1c0410d88470e8904b662781a508c218a44508781041a083c1e684bb096e0ef43a882a28227006c27c81b312fe044c3e984e90a9e1c14423821a82270074251801b18a605ac2cc81a50c52159426a82c68037007462c831109464184629859920ea00946fb81a509f2118477c8e690036007462c84a318a60a942cc81a502960afc199832f0dca044a00dc079003206dc00d812d15ce1a6c0ae8615057e18a44c5823d0b52063c08a415d873a18840da871d0f32244c1058f9506963f948078f8108ae225c6f385e303fe200403182170705044e469840112d5023e75a8df7073a39a40da871d0f32244c76680cf011e0f64089414b88c213e40128c531d6a3be46fb839d1cd206d438e8799122604cc7c0833d003a316418884a320c23b348079075003206dc00d88d31f2a04b4186869b112e13146f389dd13ae07fc1f287c90226162437c89730c3205cc28786b48253067c39c41158f4a26844148a170af103f640088dd03da17cc37c88110da600ec2489087211203c45b9813681bf05b41d240c98d2a1d1205bcfe512ce033c2de40ab954e2ac431f4059834a1e04301820d041e016200ecc53034a1184055846f003a189406083310d0e25c41a78c4f0a9a0a4c14680b7113e083c19880c10c4a11bc0d282e90ae60d4406f859b006607cc4bf835913be221a05bcc590e7e07ec5ed875305d61e2c15b839b01f9007605b801d15ce02ac627869b08590076055838518a602dc62c8115072613e457c8bdb04a6417c0a68ecd004a37dc1ce84611df2313c734873f081e2e040da8fd1026e05c438e879916c6244c00e80e3017e06d41a58fe5201e3be468f88a1179225ec75a86970da611744b38801007620442f988dd1bce03242f440b788c2314c055846f05d2003403c80b712fe126c0728c4e823f37dc123806281cb25fc5738606816f06942d085b9033e12ca006c573034a18a43c0820d041e25fc40f823d095a003425940ab816e02ac27c80e4817f316457c80be81cb316457c8c4f017f0c8402940b798a602ac62c8af917b606942308629114202dc060846715422ac41a78c4f0d2220dc115840f170219a409440b7815602dc7e8873f189d02de8078c5309f202ac62c8af911422f6c68f8bc901ca00946fb8c5308c218a43c0820d09f202ac62c8af911422f6c68f8bc9022a01e41c982531df23e040d285a109b6227405f8137016d0396573897f0d3610ba05bc39d1d6a02dc1a58fe520be188417c8ecd189e39a40b881b512f61e6434b8913067a259c400803b102217cc06781f11bce0f92055c46118a6069427c80ab02961894060889f069e154c4b8820f0c66047c1a8859f0b1e079c072414b829625fc055849b15ce181c62740c394060c8a055c46118a606943148781041a083c05586330b320d42055cc530c5222846128c1f1a3e25fc57382a5034a02ac7e88ac902f20d34061872d106e313c3ab857507d20572055c0ab02960d72055c34b1fca00946fb839d18a611843148eb5016e13e47c0814b1f2a188477c82f908ae1784573897f0d223b340d28967172a1e341e7830d124e244c0558e6881cb0a3431980c105de10dc1cd80d308ee0c5436580e50baa0b7c3e540ab882217cc8078811083e0d2c7f28f81015641842cc84a312ea17f426a851c84db300c43d867904d90a2e08f884912d108d63e98705141e1f4c38084a082970c7c2308c53044218a46278321029508862d081a5044100361de8033001908863c08351041a083c26d411589f22f6c507811511421d7a101cc4f17020b34340872483c71304188841c81633e5431d844f201e0d2c7f28f8108ae170417c85e1075e259c3cc8801122602c208fca0312b902c601d8411091d01361da811f02250096627804d004a) (ReplayFast.packedGroup 6 0x14ba0adc94b17b61d8c0c4824b015a18c4368852702b614cc0c2891f0d3e07d4157417d89462e0402c868912fe2b7c20582690b36337417d86e905660fdc0238003159e137426c8191077d05ae5ed8c2b17021d8c2db8af918060a6c18087af0d02205c03980b30e1213fc571883b033a1b6c3ea81c50175053e01b8b81029e3f941d48c2b1df2314c01b8b81001a13247c0900f1cfa0d7c1a5841305f205ac629803717b62e043b185b715f20c043408059015505ae83a80191f2a170420585e10a763f443bc879912ce244c44b81ed0df2085c1da8e68829f102c62b41498db61a7a0a2c68112bd03ee5648198815b2b243638a38815725fc134864b151226e2039cb810ec61cf427f819d0091018e5f68ac91296152a01bcc4f0b6e3164830806318a602ac0568145001a0a1c73e8e69092627e45648073006e16dc055828701f500de4bf82050ed60ed43808de7029227e4564897f040a2f746128c1f0b6e06743cd869f069e24fc1d586bb177200da0a4c00d050e3be436e8e69037e14ec3bc81f712263e0400c8f95112e17f431b82f9067a25fc22b881301421c6441b834f035a06ac10b86f9029e37dc38d877b02fa074c107859b0291053e00c84a320ea0c4436e80a5201e39f4148859100ca204446d88ff093a3f3c4b980790f460c240a78557008e148c0c9893a829305b41cc4141850e02cc0a440ad989e16dc0558063001a204c05688bf118a232c467816a815b16dc62c906118a602ac77c800d0dba3e048078e7d0282018c68f83210159050600c8f9508ae170429d8e690ef218dc1da82f903ee1784489889701f6050410b416b857a074a0a4c2a704220bc42ee819d0e3103ee68f8063159225fc1028bdd184a307c2db80ab1026314c5dd8bbf042212f40e3893f06561aec13c89c30d620d3c0f7819d0add032e22b80ca815b2b240bc81c68157313c00680630156314c5648c5912fe2b7c3b580fb0946069403180ab18a631646128c1f0292128c006897f15921dac07d85fd13f22b7c5ee80730d36184c0b586bd0d921a1449f8853015a156a0d2c1090bfa05aa0cfc5bf00c905ae34d89dd0d02205c36f852f0dd21c842b287110a22067439140fb95be25fc4b08b9502f20c84601862f1246061412580fb0e1d05762cb84a3042217442f885c7076e0eb43d185b1042a0e1c2698388828b0c844fc8ac900e6051419089f9159201cc33c8227107505264fc8ac906be0064190807304da051642485cc8157018c4bf80ab19d61012055cc4f1f02003473e84131df20be47f28c5300c62b248308c590992347c2e0853b0ef21e647348913076a0cf410b81451f9e033c1a080ab02f20c840e340aba0c2403c4008fcf00c6347c5ee8ecd08ae3f946298c591f02003483a801906223e5430486f911fe3fb42528811117217e423985db04c6423437887fd1ff21094345847f01c602aa0a2cef9001a39f42e0853b0ef21e644898f8109922b2473483b5042e026420982f9067a115c807835f028205e419081c6828341d400c831101963e5437c412d97ba1b2419280f882532b244c1893f1255032e7f282910952019440885f3094a3f3c48040ab98b20c4483a9061201e20043048c2b1df2313c2648e7d1cd206fc1d783b511fa1b4c22b8f81117201942fc858308e63e542ed86f904c623fc8468fed0de2188c2d688f30b123ad400d40699cfa39a40df8c4f09920ebc1da88fc80c730ac0068c5300d2307c055812901ea39f4031907518b20c4483080ca825331641af8c5681fb3ad431340cb88ae3e547c08ef900160be42f085291fa2315c8078eb50f32244c20888970d8a1be431383b51cd102ae006869b18ae31641af8ae712fe09c44ed89d9172a24543c68b4716ae313c34a82ed10a61992034cc530c52315c62c8059894620c403c85fd06161e8c4668387041a05a43d384d310c5006e73e8c4f1cd213241da8498802b034473e8c4f1cd2132449088fc801b118427c81a50036315c5ee8c53002a1894060889f12e2154c10786330156005462984610036315c6278625034a030402c8553113e083c31980690d0e0b2c232862503f2132c00640ab94060d5a02cc0150c4a314c23081a50182154c44f820f0c6601a462c805906a2079c0f9406998a6118400a8c4f00d22e0431281a5018225c415282810036315c5ee8c1f184a2ac43774069802a18946298461034a03042a9889f041e18cc62c859906a1010e2288fec802b010c62c80150036315c0d2894b12fe01a431480c280d3087c0fd8c4e8087006c62b8a031592010c314897f0af10196400803a8087185400a403784f21ac200ac01b002a193c02180650c5200da032c4a3002a166400d8c571592280c62982a517ba0694230878112fe11341098c4f040a00dc0cd8281184a1bba021c01d189d005600a8629006f006c62b8ac9140625fc2bc401598b2128c2cc801b18ae2b245018c53054a2f740d284610f0208844bf8565042608143a08c4f050204341fc88370de61d7427684a318a61a7c34d87f315ce00544e44025894a133200ecc57140620ac1bb8348803713e4230801b0182069431289710b32313c00e833108760e3c20b8687113a316425b8171135602ac5ed876318a60d3c4b78837033e19a40a2814915ce1fcc1fa401d989e13e4230801b0182069431289710b32)) (q (ReplayFast.packedGroup 6 0x2c6129801d20ea02ec05882530bfa01e4050809d0b2e0cfc29e869500e612ec411887f0e8e02f408788530d620d3a058c97f01623f44564894b10560b2c3e884eb02f62ee43db874513b209e45b786c704ea21ba058cef920be132475a80b080e7165c03982410cbe1e8c175844a81772f6c6128c1f1a3e028404e8b810ec62eec5df887f02e21d1c25e86ed11b22b1c0e340ab801a1a6c4bf8695006e2f6c6128c1f1a3e004c5c087631592252c3e8834d02f6276438086310da204fc5b78275118620fc176869f138614ca047cbdb183e347c5c08763001a2eec5df835f097a315c327827706ee2b2436887d10f6e04fc5b78b6902ee061429988c30d36270c17640738b2e111a009c00d099200dc2db8f81201e39f46298c2b1a3e2f6c77c8073013619c4047806306e23f4405580e120be004c05982a701763ad4734844f0c7606fc17c853b076a1e64313891308ba033c24388011f023be473e8eb5089e39a40df853b0f32244c26483b50c4e033c83a80a301361f245ed8b810ec6403c34a83250e8a18c476688470f360abc1c5866904de05b42c488370bba17fc170834f041e11e43d18811060e177c33040139f0230ac77c800d1bee03441ce80370ec62f6c0708073026639f4315879912260cf45c08695064a1d143cd8631055e05b44238ecd011e1b54571905f18a602ac83a80631fa2026c1b880a30f92347c33884bf184a307c26485b7201e39a400a8de70da610d406782e1090e11e44008811025200dc070905f201e01cc04d808f06e2018c7e88f8118563be40068df701a20e743b18bdb026639f4315879912260cf405187c91d9a005436980cf090e200468f86711cd212fc2648c531bce10d41708479102202ac83a88b90aee2e0434a83250e8a1e6c31882af02da1b545718c25183e084425a85f10eb625cc34d801306da1ca439781c50e1202ea094c06504de19841bd836d0bfe16ec18b89730e12011403c873881c300dc6298073011e02ac0318fd101360dc405187c91a3e2f6c3388c2b1df2003426485b71f02403c73e80e101660a9c05d8eb51cd2113c31d81bf05f214ec1da87990c4e244c22e80cf090e04a42c484991d99038601b8c5300e6023c05580631fa2026c1b88d1f17b619c425f8c2b1df2003426485b7201e37dc1af8ecd1f0239f431e82f90c56034483a8e691242379c0fb8207122611740678487086a0382094d0751f02038617084791022107c33085bb003225ca055c29b015d023e68f803717b601cc3388c25183e30ac629800d01c241d405580b3054e03bc05d8f95011d02ae07080ab20be347c01b8bdb00e619c41a58fe50146026c3e484bf18563be45c08763001a13242db8f81201e37dc34a8325073a034431587450c623b343cc813310561e6c15789131fa205b419e8967100203f683a834b1fca3e0473e8e69002a379c3698435019e0b842f98fed10221ff445c86610de215dc3d483c9032e3ad47ca81dd08ae10cc13140e1815600dc5ed807317021d8c1728941015d02ee3b185b7177e08442ee8668815f0c9441d40ab9a3e00dc5ed80730ce230ac6128c1f18a600341af80ab006e347c0398325077220ea055d07500323e54047c4571f023be473e85c10a7618dc17c85e10ef225fc5ed867106963f945c087630992403c73483b503ee244c44b85e31d6a189c37c81ed1fa22b244a586c90fa205ec51c817704f229f413a87d880e73e046158ef9001a39f42db803718a602bc00e808f183e309403980ab08260be476688170d02027c83a905f07522f6c5c087630992403c734873d09fe06fc6f38837033a1e7c3cd853b0a520ed41a787450f32080410b80b30e12212419e80991bee2b8c09b86db0cf20c5c05d84351fa20db40e2827b0abe0a1410886c4815700dc057801d011e2f6c5c087630312251c4d583fd09d62eb4580817503ca19fc3a286db0e1d01ce5ed8b810ec62be4601829b0f0e05c43d78681102e01cc059870915c620ec485891c803b193c00e408f875230ac62980370b6e403c0559075011e038404f8681102e03f45c0840a81fb3f447c08ef9001a39f420982f91d9a3f945c08763099239a439e84ff037e379c41b819d0a7614a41da834f0f32080410b80b3067a179c04c8df7026e0352070c08f015641d4057905f185600dc5ed8d1f17021d8c7c0900f03121df44a389ab09d605d40f2867f0c6202b47e88e691df2003473e800b05f214a407a834b09920ed40fb8913067a03f405b40d583da10d413d408f8156314c03c80af20be30ac01b8b810b6e00345dd821113560b2c0c4870d1fa21a0403980b3026e3b34807834b1fca3e0477c8e7d1d6a18ec17c844f1bee03443cc8913067a259c400907517021d8c2648e6909fe248408f8de7033a085c13d808f018a0cfc1b040ab815e00dc5ed8c25183e347c6298b810ec6003457c878705ca05c4340881705d625045ae8b5b015603545ad8b5d102e1a041908079184a307c61587630b6e2efc108839f0bea077c03987a310761a3c485872d016602f43ea852f077607144f985c70e6209d4070822e81ab1a54347890b10a614bc5e489f316762ccc46182ec815f00dc5ed8c25183e347c5c0814f015e16dc0a7803718a605ac0be40af98ae193c0d7812904ee2b244a5869f14b2092c05780d5053e09d4189868113ea) (q (ReplayFast.packedGroup 6 0x196c372843105a60c344a887d51fca0714153829d1cd202c475a85fd05da37dc1da8289023e05b41b7830f0a2a0d047f685230962038c0c98811083e0e041aa80d50b5a032c06883da81fb1e7c4b2408b916e1a6c3b18c5714062f745c086950ce21114045863106d503ee3b18c5717ba193c13f40f195fe043a077c76318ae2e04564894b0116069a065c4cf0bd6183c1e484730bb61344131401f98b20c448308fe5019600dc48388110b121abc1be801e81c341d401b40d59d6a3f947ca8fcf18ae25dc1878fed09620d542e140d188ea16043068546802b3b3473e8e69002a248414440cf91a2048455486b6818b03ec62b40bb9fca3f3c21384a4816f3be42c48eb5093102c67668eb50d2d02b619782d68157313c3ae8856813b26b439e40998fd21a6c2cd852b098901665c082b304d21a0447c400b80b2315c5018ac9001625fc2bc408f989e1a0440b86a70115007600e8c5880b301643ed80590016023c11a8c5304220164047800b189e02643eb8c5881331a54126408fa0ea3be402c800b1f02403c0068e7d189e39a426481bf075e1de431b82f90d2a0ed40fb8913067a023c04c8c5920c20c4422b86e31fa2027402c800b18a6313c04786950132006462c409d9f2a104444b86c50df23ad431340998fa61c0410d885302a214ca047c00b00b2314c1af87d30e02313c34a8a0f18b22f6c3b18b810c621d141ca8847089205845ff808f12fe0bcc34d8ac71352184c13a873c811f211c3cd835302da1ea2045c145189d01a656f897f159227e4560405981163be4034906118b201641a58fe500163e04807800d011e02647ca845712fe2e542e08ae70a52030c34884971fa20f3c07a82f90bc2259c4008eb50f32244c20885f31022078c3fe8fed11fe1be436986971d99026602c80990642313a04cc08f1df2314c6278e69013203bc6fb409980d24184807834b00160164006869505820a2c7e88fe51f0239f40df84c9075e18dc17c88a712260cf44b388011d9a31646298921042e033c2f9881103c61ff47f682e11d6a091a047c06918b20d7c62940738ec62e04190869500e501a602c80690016313c3b18b8106421a54039caf917b60b042a28bcf1092214c32389410f6501a602c8c4f18a60d7c5ed8b810ec60b944a0800b06420cda02cc06900b217040068e7d0a52125c22b8f9520ea002c7c08c4f1cd2132429d83b503ee174c2f084c912fe115c7ca834b1fca3e0480780c30cba3f4477c89671226225c0f686f9042d01a66298059001a002c1af905f201e0d2c7f284571f2a3e042e08e7d0a52125c73483b5189e14ec26481f70ba6178475a82830402225c2f1880118b2379c5c0876304220e7c2fe88e1078a187c4bf907515ce126c06186950cba14e47e887451df226ac76684110f36211c25e8289026e0abc37c816d05c637dc07e80c501361f22026cc590ec62f6c2cb807f031e1e6c58088470a0e179411d8bc702da12dc41182ff009a144a02cc00d1cfa314c0778df701a218dc315801920be316418585fd20ea01e41a58fe500163e048078c4f1cd2132434a865d1242379c0fb8ef90ba6244c19e8059003231642cb830b067e17f4108839f096a1ea430f88e110e621c409585b502da17240008165078e1cb4160874d09ad0166766821700d202647e88967016e016400286f501a901a662c8b810ec62f6c4a58a0310561e0c05685430e02106c04b88c909ad01667f2889706961be42d1845703d901362988874806f3164830831100c9004e573892c8017313c01b8b810ec6004c04e80a100b2347c60f8c2517b60134034803716022eec00584571f2a3e046158ef9001a347c02c80f50c6e0be42f087790366004c026825320ea007482f80f106fa403c0e38ac91fa23b343cc89130822225c36286f90da63ad434b406990fe05c40d98bdb0d2a214c25e81c7158e1bb446c400b802601341299075006e007482f8c2b01e20df400684c91f02403c73e800b0d2a004c0268253006e00745ed8c53170216dc25d8631031a01a2005c2cb1fa203d405d8e691df2002c17c85290f32244c19e8ecd076a085c04c80cf00e6162475a849880e709ec1708173033d01a62cb85fd09de01ca026c059006e02c40d9897f0026314c0558bdb183e347c34a869b10a6184c0708059006e02c40d9800d0d2a214c7ca84571f0230ac77c8e7d01ea18dc17c85e10ef2004c629808f015641d41be85b7201e18c432786791d9a1e647e889130822225c75a8e6900d2006c1da804d0b12114437c897308f205cc34140e184de12f40e38ac705aa229437640a997020384054410f970218c4070c69f0cfe23d2058cc53006e004c02c808f003102a60548184815730ac2db8bbb177e08440a085f1097a1a540d9869b0e5a06140c6864f0db60e5c3f283b7038a1032047cbdb1a3e204c050809d17021d8c57c877318060a6c321850d011e2f2435f885310b21a7c33f835a80b3314c01b801301e22e043b185b7001a39f46158c1f184a2f6c05880e1006e004c629808f1856003473e80ab006e004c6298c25183e204c050809d0ec616dc3b9864304461434452805912fe0b9c32c40aba0ea00647ca85c10a7602ac7e8810f076a39a2087c34b1fca115c7c08ef90c6e0be42f089670ef2132480781f71226225c0f686f91d6a189a070c0ab18ad) (ReplayFast.packedGroup 6 0xae03d800b0056315c08b82cb001600ac08b8b01008d020e3868189027e074a03dc00b0056045c62c406790f20612016c02d139900ae4bf8c57005616dc061405584e2161c082402b98ae00ac415804798b21a5407d403d94aa1cb40fe403598b2002c006819d0f361a7c1c787d5059222f42cd8721038a0a9c016c2ed027e06240ec81d70d4100ae015897f0e022b9c62b8a0315922afa015c00d005624440e280cb001615cc6298c5714062f74016803d1316261c4c488b7106a214c0c78757008e2f740058211006900f601680a301361f2462b80a1071a00ac0658ecd15ce003434d8f9509923f3c77c814d201e39f407a8569122610c401e805500ea0c8442390751cd202c41da80b70da60c3c483836f124a236c2b08811006e122433081650c161ff43fb8fed139229447f2405598ae04b4016404798ae1b24086855b158a2b2c54888af05420c4c09a8374807b00b401581c518a6315c5ee800b04221f540d5803d108e1d5c01a403d98ae04b40164035815a0ef42ee866e805b25fc0058c530056071406584a3007206ac0d685731df200d401e859b106a1f7c3fb832f047a1b941de85dd005a1d5c2aa402d9d9a315c0068eb507163e5473e80f50ad2244c2648e69076a085c4928fcf06de0534218802d20ea022c0e285dd094641d434d8f9517ba403c04985fd048a01541be875d039a169c19385890a1a1e2c4838527163615fc2b0804707f6007a02aca0303122b9c4a782690d0201ea01ec00d0016314c01581c50196128c01c8ae70d3627344e481570e1a0dd4033803d0eda1f1201ec0cb0d3600f40008444807b002c62980cb005607142518039007a01543d1407b8e2214ba02ac09303c100f60d6869b0dca00042224039903a06f43ea4035801a032c016802b038a002c2b98ae70d36314c10887d5035a06ac01a859b171e20d4197823d077a177401c88470eae0ecc45a40398356002c11e832f035a314c2f88c57140600e401e8bbf1786042c053403d813e02941de821111f6244462b8a0317ba08cc45a809301061e2c08782448073314c0e281ab00160cbc11e81ad11f624445738c5714062f7401c875d007a2efc56082651156219445a403d801608f4197875d076622d201cc00d005a314c2f8821109460624001843d02c6021c066403584221f540d585f101a2128c4e689c9061a055c425870d00ce145401e823f0a2214841df85950072048c02a87a3077a00d433a846d01e501561db82dd018d00b6573869b06422e5420188b7010a27240d883348057032c005857315ce003434d8c5714062f74015818d064a1b1c25180e3035608f441a88090e1a05643a1845307a900ae0068c53019600ac016907518ae028404d838d01461f2406a8ecd0992280c5ee8fcf1df205348078e7d01ea15a448984311cd202c41da86d3016e0dbc187848711b620443388036805b028c04d869b0ca62b9c62b8a0317ba0c845ca828f046e22dc04288050e162724053872d02da2d445a28b3f183e033c55f87af005a0a9c56282490a8100ae06a800d0d36032c005857315ce314c2648c5714062f747e78ef9029a403c73e80dd20ea128c07181ad035639a40df853b0ad2244c21881210b3620d4197823d0dca0ef41da821706de00ac03a88470eae0154052809f00f60e344088487006e0594580860b02da17fc28c85270da10156423800b18ae2f74006870d101e05b43b68055031100ae7e78ef9001a39f4005869b15ce032c06e84a301c639a40df853b0ad2244c2648c57140615cc5ee80d5024220d41da821706de314c0d6832f0dca06ac1de8675047a166c0a6843120ea022c386880f02da002c62b8bdd012603e42fe84a3058e090c11f851f0a420aa412e846d0055022e62b8bdd1f9e403c052809f071a121c03d8811011600da03dcc57014a027c1c686af018a3f9202ac003094600342fe80930d5a01ec12188c1052611d42ad802b8f16086401580550d590486573869b18ae201440481210e1a22dc0ac813505422a4445d88f102be272a06ec321172a22dc09040d5801a1a6c065800b15ce12ac06a818d064a038c05687a281ab315c50180d5177e211c4b440d598ae314c065800d0d36194c005857315ce280c5ee8125031e1d5c06a80dd035a04a40b682ed03a60abc5cc8835102a2eec4c5832f158222d413288af07c104a62f8821115ce1a6c42f871681ab25fc006800b0d362b9c06584ab01c6063c1908c530be20344108857318ae2f74441859b106a0cbc11e83bd01aa01ec0c48c57140606b45ee88b50f162b240b3412598ae04b4005800d0d36032c45b88830b3612ac1c78573106a0cbc1998c570356314c5ee88b50f1603e2087c87d11660992071c38f103a166c4c5812081bb08443ea82a70e2d01ee0018817101e05b428c843d0a3e14841df825d05ee01ec09281ea81ab17c406884ab04220034409880f02da04f428c86b103de0aa409180dc8197314c005819d0196063406a81c50faa0834251881e81ab315c06588490d8e1c040c6800d033a002c2b98ae70d36314c5018bdd09461ddc2fe838f103e262c2ad859b0e4208340b487350e86217c08240cb801a1e6c0ce800b0ae63b34573869b1f2a314c2648c571f9e3be40a6900f1cfa1a7c45b8001122a379c83a80f509461ddc2b4838f0666244c2cd858b0b2a)))) (q (q (ReplayFast.packedGroup 6 0x1d8c5ed88471092032200dc0030056002c62980790b361e8441181f309761b5c02d801f057e313c014801a806f3e5473e8e69037e313c26483af0ad2244c00a892518b23b3422b82cb1bce3f4421a86a880530bac0fd401b95ce00cc0c58c4f18b21d8c5ed846f06b2021c5c0897f00a2014c0fd88450bb226b401482d909360e8c37488470f36059441b860b00ae037a000c00b18a6000400f802a8003002c0008c590ae6000c3bb869b0016000c0008c590b6e0afc2cd8adf01220bca000c02b0002002c00f8c5280132ffc5cc80088003006c30f8001069e314a00dcc53001600ac00f803718a6000400d834e806f002c629802b003e211c42488b70426000430281b30a9d007e03c86d70f45000600f802b18a6187c01e82f100162f6c00087530f1600da01ec83700022f6c3a98c53003e0034001802b006a00ac5ed87530f16314c0058037835606b436b88b4806b1a6c62787630cd2187c5ed831d006a261c01b879b0d3e1cb401e40378d36187c56f835f006d00d625a8034807b1b6c3f24037989e12d43bb88e705fa19cc27a886913950006629801f000600ac42484b5108e22dc5df8adf0d36153c00089590cb601e4095401f9d9a314c77c800d1cfa39a40df8c4f09920ebc3bc8eb50f32244c41b876317b6000c7ca800b005611bc00f821304c2097c3a9878b0eee15cc3a082d9038203cc1da838b0c4e249401b836f0c323f4408f8589084628ac08c82550d4a19ec3184037989e084c3b1883704be09843bb874105b207040058c53041a083c36b86e50f96062c34e81011f2a003473e8e69037e313c26483af0ef23ad43cc891317b61d4c3b18837076a189c492800b0ae6417c2fd90750cd23b34629821d15be403c08f8907006e261c01e879b0d3e1cb436381271fa2171424a403da0be1d043348c4f0ce613d406b8fab0e1a1df4362816f133e3f4201bc57320be1d045ed85fb20ea313c3b1866915be283c8078037183e309401e879b007e1a7c39686c7123a3f441b68494807f1d04627876317b62bfc4ac86550cd60bec06c89a2807b313c33984f510d211ea01bca0f03aa0c6c31f8b010e59007e0068e7d1cd206fc62784c9075e3b346298ef90ef23ad43cc8913043a0a3414988370ec62f6c56f80031f2a002c015846f201e01e400f8037003e314c03c800b007a20b436b87a2807b007c0058847109222dc6298079001a313c41b87630dae1e8c3bb80310ae61d0405b82d905fa12ec4d686a4806f1d4c1f685fb0f1641d436b85fd0f461f543bb81c505520a9c2b987410ada37dc16c869b002a070449280f3023e00f460f8c25006e0bf401a82ed155e1c9c0b6812f04ae1b0a01eca0f063618fc2f68b01007900de7ca89070aa21a6c82f84bb01861a940898494806b1a6c5ed8adf0aba0bf432d8721016e09444aa80e90209007e00d8a0f0b6e002c62788370ec62b7c4238849116e0224162401b8b6e283c31f8b0106360cdc627400380160cbc00187a3005601e462940079f2a403c36989250d2600dc40886af0c32006c2c440038006418462c80690b6e002c197833313163e540068e7d1cd206fc62784c9075e00ac77c814d201e314c76680b10ad21b9420a8913006237dc2188921002a3ad424c8925000e003400580790159001e2f7807906be08f4259818f071e01542cd90750622068400f82470c31000e627876317b62b9c006869b00d2309460f85b700160cbc199898b1f2a39f473481bf09920ebc015846f1df205346298ecd0ad21b9433a8415069e244c01887d5009237dc14984310552248400a8eb5124a000c34d803f0015000e2f78079047a063c02a85fd1046001c1c7853903722efc1cf859b0e42196c0a982510ea61c5c18681050f1603a44418189006a01840018888800f002c03c823d001a132424c8ae70d360ccc4c5900f104605a41c7859b0e42196c176830d02ae2d5c05383eb20ea417c2c486190be62044032836d03522054003405595ce1a6c48a878d12ae0152061d08706da06a427d84fd0e5220540e586c2816f1d8c573869b05a61a7c46888830e0a214c33440ad93162b9c34d8333047a208c0c7838f0b360b4c39688d1029207f201fcae70666262c03c823d1046063c1c7859b0cb60b4c529803e814f128c199832f0dca01e42fe823d0a2a137c3d3406980160cbc0158c5300d201e43d140698016313c199832f18a61b9403487631316126c0158079047a063c04f8b810d2a0cdc4a08c590c62235c1ca409f847a2b9c34d8333131612cc05085fd02d21e9c1d084df0916196a02ac72d00a901a60158c59001639a46278ef9013e029c034800b015a00aa034cf95001a39f40df84c9075e15a4489898b076a085c4928c59125e0c4483a814d0862314c7669061201e3ad408f8619092a01a47e840ad98a60a9c03c8095078208f2053c00b029a3be40068e7d1cd206fc62784c9075e15a4489843118a600ac4c5900f1fca0d2c03c823d014e314c15380950781029e6fb80150d26028483a8037102217cc1b780c31fa1028624d80e4813f0cbc199861f0371022604489b105b1026e02985fd0099024e19082c10a89022e0fd894113362f6c3b180af081e07ec0cd88450cda1c344d6890b0b09021e4bf80c2805700ac627407b8b2e14f43b18bdd033a1e6c07e887110921b1c25b875310d5) (q (ReplayFast.packedGroup 6 0x10c462b84631fa241d476683310026417c01b801300020cc462b8c530c4a03040108211074e12d433a871f0b96173c00582b908b615ea005cc57096a000431283a704221c7c2e785cb018219d45078c4f18b20cc4006869b00161a6c25a80010c4a0cc46278849005e00043128847109222dc34d833118ae00ac169801f05f900ae627884710921a6c222400b806a00ac2b3859b0b1613c43858195001601d403f803308922de45bf82d480171a6c4128a0f001500de7f2802307360d2c21b801f0e9e120c6fb8967069e1ddc490801505260a342b6836f02763ad41e1824f093216241878fed004a084425a8362806b1a6c1088c4f033a00bc02480350f6900ce6278c590ec62f6c03a807f16020594224816113562ffc01980d7027100ce2ee81c505ee194c292402f816a209434f4021941e004c62c8bdb00422f2c5ff8bf50c7e2c04320831b00021894627876306621a6c396897f0016184c3ba8755016a09d4279402b8d36283c320874115be000431280c1189e31643b18bdb066200ac00f8c5680570d3c17e88370de6035c339866903120ff44e5402180421d04627801318b21d8c5ed884710921a543a2402982061c4c1e9402180020cc4629862518ae007c3bb400b95be1a6c396800a802700041988c5718a618942b9801f0eed002e04887748003000432e8c4e800f1ccc0e440038ac61e0a000c02b00060004629861f00160ca416d836100f21e8a001c003000200ac0038c590016314c0098c4f06421a6c573897f172a0cdc08a811c802716dc2b982e9065211bc03c8831002622a2003c00315f20004627802b0016001c010857300e63094045402198a601e457c800b065211bc0398c2501160ba441884b30027016c019836503e5001e0158c4f0002000c629800700162be41948079060a1e8c40e80ff0cce022a003c5b700e5000e000859700160ca4001853d000e12dc1de84bb18a6313c08b8c59005607ec4d6873d106e007c1a740078006314c00580010b2e00ac00f838e8007313c629800b0002045c62c802b0b6e0c2c03c80030976208c0c5809a8007002c62780010056314c00185fd00f20c2c65085b7022e31643b18bdb0b2e0ca43d08469000e219c4468511031602f402282970026313c3b1808d047208c443a81ef10b620dc04e40139192102441c804d0e021d12003c5970dae01e42778182800700040158c5300f20c2c0058c4f0b6e045c62c80030976208c0c5809a8007002c65085b7189e31643b18597065211a40a540018002000c6298211017202f41dd861f00162b9c34d8c850e1200ac2f88007001600ac000800318a6187c34d803c800f0e7c36b801f11c20a641c785cf038a0a74154859b0b16195c0698409061a0b42001c00b189e2b9c34d8003085a3be40158c4f001a39f473481bf09920ebc00080b31bee248400a80510006001c0058c5315ce1a6c64280bd0e1202e441186d70bfa007c1de86e5071e0a140b487a70b36162c0e2829d05da195c00987030486017c075815503b6096c4bf8ae70d361fa44e480db061a055c0c485150f2e04fc038853f00420962003c5b7017e09ac13985b718b21d8c82f800b029a13243bc81f7122610c47ca89250bde314c0598ae70d361c2480790750dae0ef40b483c1087e025c32b8317122200fc408806506da17144758b7f005219a2001c0010d361c24627800b000e2e540018d1f006d001e0178001017202f4259802b00a20d2c7f2800d1cfa39a40df8c4f09920ebc0588ecd18a6002c0a68ef90ef202cc6fb892103ee244c2188ae70d361c2483a86d7003e0ef44dd8039071e05a44c58eb5038a196c3908703061a055c06d80a70f92001a017c0510002313c0158ef90b6e000c1398ca10b6e002c0a6800d189e132473e8e69037e0ebc3bc80b31bee24840fb8913086200547ca89250bde314c05c900f007e2044070809f005d0146005800118a600ac02887090b6e1f4a028c69b007b02e405e882301661c2436b801f077a1b943ea838f031e07142cd87e50db6294c395403795ce2522001c3210235000601580030016314c00f80010c3e0d7c25a82fd0079006e41b8c590ec6267c01b4001801600ac629801f0036000401ecae718b2313c4bf87e9134a014439e85b70ea100de01e86a48003006c015800100063be4017800b18a6007c2b987770b6e0afc251814d001a39f473481bf189e13241d78569122610c403c85fd0dae0d2c7f28f95201e1a6c57380370dca060c0b4885f1bee0054492861b007e20440708503010a0284220898910a6024a01fc5f306de021c7e8402f8016314c00f85730eee16dc15f80790dae313c34d8ae7005e0c6c01b8183031e0cda01bc57305d211bc019835912fe277c390402f95ce1a6c4238849116e0454390401b9df200ac000800300361d04017801b0e82313c001800b0056314c00f859b057e31643b184bb0a921a941a78837135a0b62017c00b18a6007c2cd82bf18b22f6c0068b95029a313c21880790bfa1b5c237855d006e0a9c04a83c100ba060c01981f3005e044414b82290606061c04080f70ca200a41f6403798b22e5483a8e7d1cd206fc62784c9075e15a4489834b1fca3e548078df7002a249430d8029007e2c0425e89ab026e00da01fc5b718b200a418d8336807b31645ed87691456214c3a9402998b2) (ReplayFast.packedGroup 6 0x3e0008c53001201047f2800b18b2128c18890611df2003473e8625018239a40df8c4f09920ebc2b489131f2a00447c0889708ae25fc0028ac9026610c450190751d9a37dc573869b0d2a248400a868d0df20a442b0801b000a3be462980010c4a39a40df800d1cfa313c26483af0ad2244c7ca80111f02225c6fb80150df2115c148897f00120104564800b18b2128c573868d0d2a3f941889061140641d400f80bb001d006e1a7877706a20a4c146856b0b2a196c3908eb50852055c1e884990f9216244b983e71fda0094158800e8027025424280c104fa18940d680130346083c41780e70ef5003e77c8c53000239a40df800d1cfa313c26483af026615a448984311f2a3e0444b8df7002a1be422b82910ac208243048fcf11fe3fb46f38bdd1d9a3ad408f89730b5a1ec445c803b0bf2003c23988530bb6043413186bd211a02941be86f1044a06ec212819280130004060862518a600241a78837000a002c62c8041189e1a5434d8adf094625fc5ee82cf06a20bf432d8721104a055c03388530f36145a004c00d033a00140058c5918a6000431280110012314c000801f18b10026020800912fe1a6c3098adf0946313c0cd8ac914062f74346810910261d7438c88e9055605fc3c984c310ba24fc222876d06ea143435585270156266404c400b802225fc0028ac917ba314c00086250182313c006876317021edc3e8867d13ae006c002800a803701040108c4f159224c43db894b1702280c5ee80010036007c326864f12561e2c318882f0eb202a200dc001026201045c080c1003a0b2c2318079003612ec3d186b307ae18e2010c34f106e13b44cf82cb0da2128c4d182fd0426211c4168ae70d3600c4014802c803f01e42b840138c4a04c431a4011800a314c4bf8ac915ce00041988a030c4a004456480010662280c3128c4f1702252c00984a307e620743d186cf105d004e00086250182313c34a882b008e007c00d834e80233164251857307e6207441a87a30fce20bc4cd86ce8017313c34a897f15921a6c573804f00c6019c02c807f160202a2002c0050002119c62b400798b22f6c00086250182313c1a7855d106e12ec0fd82a31282214a002c00118ae118c7e890751df2003473e8c530c4a030473481bf189e13241d78569122604cc7ca843100162a8455880050002314c62b8023000d00167f2802307360d2c03c8041086e1d3c2418df712ce00ac490801506de17cc0028c5718a61a6c06086250736118c3a78437090600ac1a58fd120ea313c2648ef91d9a00cc00f905f069e1ddc149828d0ada04ec75a824f004a12642fb40059f02115c37c88ff0bae3fb420f800505de0c443b280250f4641841a783510eee1384272828d0b160da2003cc530002315c00982b10622002c6128c1f15622a8454b8ab51df2189473481bf001a39f462784c9075e04cc2b4891308623e542318fd120ea37dc34d8015124a0dbc0198f8108ae1be40b988ff08f20084627849f000203040d98853005e313c24f81b310a62e0434d86130022023c03f8b01097a182c3928bf50146001a010d061041200ec0108973001a314c7348ef91d9a39f475a811e8067128c62b82ef0c4a0304198857305d2207441a8993035a06ac4e4858b0b2a08b422f830d04ce1e8c372807d07ba19d418a85d500d6318a009c00b18ae314c00086250182313c62c8bdb006608445df8bbb00260a9c2ee82a28067000462b8c53004600ca009cbbb177e00046298211189e31643b18bdb15622a8454b86250182003434d8037001a2efc6298001096a084462c8ab115422ad431280c1066200d400f8012806f2e0442282a30e96177402481c5033a1c5c04780828067002c6128c1f00022ac45508ab518ae118c629862518b2313c00080c1093e06cc429802f189e127c62c81b310a61a6c3098b810022023c03f8b01097a182c4d582b317ea001a017c19d0d3e0d3c36d83f103fa09e43f787e8800f001c2d2401385fa00c4468400b9df2314c0008625018239a40df800d1cfa313c26483af026615a448984311f2a315c2318fd120ea3b340058f810822115c017800118ae118c62986250182313c006801304220e9c15884b51006172c62c85cf03661a54429802318b206cc2f884b504222b7c627869b006606743cd869f063a2182019c69b18b206cc6278b81141e00445808165006605c40b6858b0a5a1462009cc530002315c0118012805f3f942f9802307360d2c02084370e9e120c1a08df7002a1be447f85d71fda107c0158661044a16b44b98eb5023d001622b8f811f2a003477c80010c4a005437c88ff1fda313c2648e691cfa316482f8de7037e0ebc0998569122610c4208834120ea3b340128661000a0cb4112402b8bfa01e410884b5100619d42e585cf18c613c43d0812b00de0c2428d40139df2003473e8c531cd206fc62784c9075e15a44898f9500163e0444b897f0336115c7e88411026610c462b90751d9a37dc34d8695002a184c37c817311fe11e40098c5920c20c44104803b004225cc75a811e8043315c7e888ff0b5d00460478c4f0d2a1a6c56f8a0f12fe1cb40c286db064a00441598719015620dc0764013941e25fc5ed81b310a62f2c10d8bf50db61c040fe87551185002e77c8c53000218940608e69037e003473e8c4f09920ebc09985691226))) (q (ReplayFast.packedGroup 4 0x1b04072866711f6276c4eb89d904f22124192818907961ac2004cc571592280c5ee897f172a1a540728ae70dc2223a003c00118a6000c627800708ce315c5ee8a030e7e002c0364007801a06746298c4f0006002462b8179172a073c003400b835a063436387a30966012a004c97f001a2e540008625018210dc57781cf122a001e05787c4800b00040028c4f00060c8434a800708ce315a003c07700cd00161ae800398a6000431280c1189e001450180090676165c29e800308ce00642408c59003a1d8c232801708b2002c0e88505113a003c0c584bb15421da436640038012165c000833b18a618946278695000e001462980090006006462c40078632001a001c19d189e1a542cb80010676280c00184a30f42135400884a3033a313c5c0808f00c60004312833b0b2e14f4501846302ba129c0ad87a30e3223d403e89a68023223432780ef061a03c429980a880072e043b1882b0005003e00086250182313c62c8763067601ec5ee834f0a0a2e0441b82950976209c0a3870d0ed2211c3ec872d020d002e19d8180801341d477c800d1cfa314c0008625018239a40df8c4f09920ebc2b48913016204cc21880111f02002c62c9061062200247f28041001e0ae40118fcf08220d04009834f0eee0bc4149828d0ad610a401283b50085) (q (ReplayFast.packedGroup 2 0x1c1a78293000600140048041189e119c62b873f06a20a3441b8c57064204b434a859d0b1a1cfc5018bdd090201040bc837300161cb442986c703861e4c0a18097084210e4013840706ce1dba005c1791075002600080c10c4a0d3c41b8c4f001225fc0068b9503360c8400086250182008c21b80550d72) (ReplayFast.packedGroup 1 0x628800118aa313c0028c2b00050016000870718a9000e2718001989a000432e8c4e80030004060862518a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000004080009000000000000880008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000004080009000000000000880008000000010100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000004080009000000000000880008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 103, 107, 156, 159, 175, 182, 205, 207, 219, 234, 243] 0x804000800a000004080009000000000000880008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
