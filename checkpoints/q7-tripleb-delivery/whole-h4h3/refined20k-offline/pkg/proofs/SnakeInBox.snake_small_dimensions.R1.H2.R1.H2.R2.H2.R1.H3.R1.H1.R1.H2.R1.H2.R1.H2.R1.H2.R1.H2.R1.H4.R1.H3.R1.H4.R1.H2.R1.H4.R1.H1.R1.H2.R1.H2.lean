import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111d9)) (.fork (leaf 0xda1942682d) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd1d9c244)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21dc39857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe95cb252)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61d439853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f841) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf8dea25a)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7)) (.fork (leaf 0x1be2844f81f) (leaf 0x148860))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf0dda256)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc9d8c240)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6585b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd55a3246)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39452865)) (.fork (leaf 0x106a0b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5d64234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xed5d3254)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x116a2b)) (.fork (leaf 0x1e61dc39863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1da2b45282d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c54869)) (.fork (leaf 0x15224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437869) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc558a3) (leaf 0x1766e55c8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf4de2258)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1025fd260)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1722dc1c837)) (.fork (leaf 0x15229c52889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1161ed)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x123816)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61dc39863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1da2c45688d) (leaf 0x17d6f32a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x133836))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12589a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1f61ec3983b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5a034)) (.fork (leaf 0x13e25c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1288a0)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d632c5586b)) (.fork (leaf 0x13a2444688b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1005f93f0)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10b13f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x16eed629e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c5786f)) (.fork (leaf 0x16228448889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021e434839) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb7d68236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e478881)) (.fork (leaf 0x1be2844f88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219422825) (leaf 0xeedd63aa)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61ec39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e891) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12f82e)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10e615266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12d8aa)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc8250)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11218d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x122814)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1035ff260)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd259d338)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1622bc54831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea5cd252)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b45288d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12e82c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1726dd2a0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd9dac248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4d897) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2fc588af) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe45c1380)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xffdf825e)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd5da4346)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a869) (leaf 0x139842))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb6d66234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f897) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xee5d5254)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61cc31853) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63b47586b)) (.fork (leaf 0x15226444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xda1341680d)) (.fork (leaf 0x1422744c821) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfcdf225c)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437831) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf5de4258)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62744d81b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c7250)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10e18d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xced96242)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda19416825)) (.fork (leaf 0x1161a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x102dfe260)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x16b6cf29c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758af)) (.fork (leaf 0x12223c46889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd45a1246)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4d62234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11161b434))) (.fork (.fork (leaf 0x105147) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1da2b45288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x114197) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f80e)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfb5ef3dc)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10c16f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6604c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf3de0258)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5250)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1308b0)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb215c2a853)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023c4768e9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12b8a6)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13623445883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x10c169) (leaf 0xfedf625e)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1d439833) (leaf 0x134838))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12681c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043f879) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11e80c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63cc758db)) (.fork (leaf 0x1422744d895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0x129822)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11718d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x103e00260)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1151d9)) (.fork (leaf 0x1da1b43284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c336)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3a472865)) (.fork (leaf 0xf21dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe9dcc252)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdf5b736c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf95eb25a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba56d236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x87)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf15db256)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xca58d240)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xff5f73ec)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac738af)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd5da4246)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43b869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6565234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeddd4254)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181df)) (.fork (leaf 0x1e61dc39833) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b44682d) (leaf 0x180efa2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12789e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc6d8623e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdc5b1360)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf55e3258)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d239c728e3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762744d81b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xce595242)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14227c1081f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1025fd3f8)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11318f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123896)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239452865)) (.fork (leaf 0xee1cc33837) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a824)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61dc39833) (leaf 0x11161b268))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2c45682d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b9370)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc4d82302)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xfb5ef25c)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10a16f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdb5af24a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe5dc4250)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x130830)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c6989b)) (.fork (leaf 0xde19c2782f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x114a27)) (.fork (leaf 0x1a228448889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4781f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12b826)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61ec39833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac718ab)) (.fork (leaf 0x11e23445883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc8589310)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xba1540e815)) (.fork (leaf 0x14227448821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfe5f525e)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62bc5582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043f87d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc157b2f4)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf75e725a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d432855) (leaf 0x1378be))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc838e)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11518d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x122894)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x167ec829a))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1035ff3fc)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1ed)) (.fork (leaf 0x15e27c4780f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x138840))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeadce252)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb836e)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc3d802fe)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12e8ac)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x10616f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd219c32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12581a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x5602c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x128820)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xffdf83ee)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10a13f) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd65a5348)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021e43a859) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x11b806)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7c881)) (.fork (leaf 0x14227c4b81f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xee5d53a8)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758730c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e891) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfcdf23e2)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c434831) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdcdb2362)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3783f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc05792f0)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xcf597242)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15a29416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe3fa)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6589b)) (.fork (leaf 0xde1ac3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xba15426845)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da39462865)) (.fork (leaf 0xee19c2b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb5563234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xecdd2254)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1101df)) (.fork (leaf 0xee1cc31833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x109147) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a2944682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x117197) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c64869)) (.fork (leaf 0x13224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfbdf025c)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c440871)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x6704e)) (.fork (leaf 0x1be27c4781f) (leaf 0x149862))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf45e1258)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x112a23)) (.fork (leaf 0x1b62744d88b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe65c5388)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x101dfc260)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb956b236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x85)) (.fork (leaf 0x17e2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf05d9256)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622bc5588f) (leaf 0x184f02602)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d638c658ab)) (.fork (leaf 0x15623445883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf63ea)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec5588b) (leaf 0x179eec2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdedb624c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f861) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e88c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2844e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1298a2)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x103e003fe)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c449b44d390ea21dc17244d186ee11b2265c843108e26fa16bc7e309950b5616a82d705bd133e4ad8775119222b2266c2530f7a132e3f382f0899319cc52a866c898f03dc07c82ec898b255c4a4846889871184260c2d1059e0b7a129c9b10f72094c3de42c985920b1c16f44bf8f2220b225ec2ab05620bb225dce751d090f461e88ca0896f0f4464f44b587a23272259c3d11935128e1e88c98869f0d3c5da449b869e2eca24cc34f1761125e1a78bae892b0d3c5d6436786ce2e9a249c367174911ee1b38ba288bf0d9c5d0445b86ce2e7a1b4c369171111661b48b8688a70da45c2444b86d22e0a223c3691701110e0058b78887f0e74591443d873a2c8221bc39d163d10d61ce8b1c88670dbc580438f871e2bc2218c38f15dd0e4e1c98ae2873f0e4c570436b95a60e7c1b58ac4885f0e7c560442d93461de2214c99f0ed1108e4cf85f28823268c2844407933e13ca125c9a104950fae04583e186be03a21eec5fb0ce10f6e180852d0f3614821e9ccb3196a092612489ae87a332540008c96805303a401480ee872f21e443d82e486ff25f4475437195f22bec1b6c53713510da65be831b16fd0d9e5cd860717390d4e5c589f7171905765db8bb902b90d3e5d4832b175502d62b980b5135503965b48b6713e22cf2070c0e116a5002e0058b6316a6058c005839b073a2d8c0728b1316462cd4005839d06de2d8c0728b6516922d2c59e8b3116420f445884163964e27b459440e596a62c244f08b0a80170f4c072839d164a0e6c58b8397160e0e3c57b816306a60d9c1b4836d069e002c7418e81150d002e0058a94869f0d3c551436d86e22ab21b4c36d15750d9e1b48aca86a70d4c56d416386fe2ba2072c39d07360dbc1c7839316722cec5938b2916462c4c58a8b0916062bc457180e506d60d9c5618ac5157e2acc0b18ab081cb2b4c56680e487a70e741cd836f169a2d3c59e83c3166a2c8c58a83d196022be44ee8afa87872cf459389e916510e7e1cf8aaf05fa2ac21cfc36715650e7658c832116350e6e1b7839716090dbe1cd839d06de0dac1b38ad515ae2b3c5618ac5157e2acc0af8ab0873b0e4c572439b871e2bca1cbc39707260dfc5734397871e2bd21c9cadd00062b7a1c7caeb06022bb21bfc35306de2b621a9c36906a62b221b4c36d06d22ae21b6c37106da2aaa1b8c37106fe3a0473f8a8486ff002c5494371869e2a821b7c35306d62b1a1a9c36906a62ada1b4c36d06d22aa21b6c36d06de39fc73e8a8286df002c548436d869e2a7a1b5c35306ce2ad21a9c36906a62a9a1b4c36906d639f473d8a8086d7002c5474369869e2a721b3c353154a0d9c1b48e791cee29f21b4c00b15150d9e1a78a9886a70d4c1b38e7b1cf229fa1b3c00b15190d4e54d834f93422a5a005c99d151100260048a3500150d360048a3300150cde0048a3100150cd60048a2f00150cce0048a250015001e0048a0d0015001600289cf000d0cae00289cd000d0c8600289cb000d000e00289c9000d000600089c700050c6e00089c500050c0600089c300050bf600089c100050bc64d1899f13750bb64d0899d13710b964cf89a3136d0b7e4ce89a113690b4e005899b00110b2e005899900110a3e005899700110a2e4c7800a85072634005427b92e2002a13cc921001509de48f800a84db2474005425f90b6002a12ec8590015096e42b800a84b3215400542578f12001a12ac787000d094e3c2800684a31e0c00342338f02001a116c77f000d08963af800284471d6c00142218eae000a10fc755000508763a980028437186c00342198c32001a10bc615000d08563098006841b184400342058c1e001a100c60d000d07f6305800683f7182400341f98abe001a0ecc55d000d074e2ad8006839f156400341cd8aae001a0e5c555000d06f62a980068373154400341b78a3e000a0d2c519000d068e28a80068343144c003419f8a22001a0cac50f000d063e286800683171394001418789c6000a0c2c4e10005059e26f800282c71374001415f89b6000a0aac00709b200120a7c00709ae00120a6c00709aa00120a5c00709a600120a4c00709a200120a3c007099e00120a2c003099a000209fc0030996000209dc00309920002098c003098e0002097c003098a0002090c0030986000208fc0090982002a08cc009097e002a08bc009097a002a08ac0090976002a089c4b70011044625a800881b712cc00440d98932002206bc4950011034e2498008819f10dc00440cd886a0022063c43300110316218800881830dc400440bf86de002205ec36d001102ee1b5800881630da4004409984be001204bc25d0009025612c80048127095c002409184aa0012047c253000902261288004810b08940004077843a0022037c14f000901b60a6800480cb05240024063828e001202fc14500090176090800080b7047c00040598132001202bc0970009015604a800480a7024c002405181220012027c08f0009013602e80048087016c002404180ae001201dc055000900ce0298004806301440024029809e0012012c04d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c3a842e785ce26c2258c0010ec10d361a684b08e331c644d547178e2e26aa2b0c3210ac11e7e3df89b08f131eec4d841418c0e26840a042278002089a2a5c08d1346152a3c3c7bd13610dce18d812285d30ba44d842eb85d626c2177c2ef13610cce19983728c3b0cac30e40678602019a140c28113591e1617e802684ff09fc4d64261800a098221cc3350871018600180608bc70c6c2f1429f853e26ba144c28913590a1e14389ac8f070d344c942a7854e26ba14ec29d135d1e0649b89b28eaf24ec4d940098012265238ec93313651c6e38d89aa8d971b2c4d444d7927a26ca25cc9391365118e23189b283cf079c4d541e983d226aa229c4d7135510de180852087271c744d54163801212e2051c45301462dc40728b6716d22dcc2e38b5316ae2d041c98b27016a2ca2051c757086e2d4c0b1875701460e4c5a18b2b086a1a3c1b88431073e1aa42178abd13a62afa0b1cb3d1682058c1c940a3964e028c594477f840e07b23bcc9ab0e2e297438c476d8e4614d42c4476997d619fc5f644a18012128425c475f8cee0f723aec7ef0fee26fa354c6a915a110de21b8b5a8eb711e4721475988f239023abc43716b90dc61b88afc8d1f1a3c5864755935214cc3a9c9a90e0a1b3a3a5c419081626f23a3ce15122a385a3a0cd090566342a39ccc3d0e1230fa39acd590fd2356a395c829043e1852393c68d03660bc438ac00505d91c3663d821118f11c2e6258c3d141230fa371c7f1137d1b7e260843b06050a1614289ac882f105c4d746c9935a0a244e882848d6f08d417346af846a26c2356c943128226fa317c949129a26c411a83a28c531f943f089be878b08c41e283a68afb08d423b83a289cf18a431782e484231d044d58210888726ac0f9859083c726ac0f981e3087b071c0e282de8867181433442a3854626ba1e1c37b07e60e8a1cec2fd09cd0e6e31c863305c90dbe4d486d314a21b3a1b4c5fd0e061bda1b3c79b0f2e0b921a9c0ed13be03ca1a7c315062226f215dcd090576342a070c82b14da209a005c3530d5a0d3c1b3838f17320da421e843300160dbc1cd839d16f22d9c5bd8b27078603845948b690afa2bea070cb01162a03845938b6716120372070cb2316222c8459b8b4901c22d7a219c4331662110c0728b44887b110c072843d16922d840058b7a8d5b05745e1435397ae2f543568353178d1ab61c78b950926126c22cc15d17810e3e22c86ad086e2d841c7843d16951ab65bb843716b62d4c5ba8b6913e62d9a21bc38f168e2d141e1839386d62cb21c7c36b08662cca1b5c4370d5a1abc1c783930d520daa357c37115fd1ab63478b0e8d532b340258ace8d47321c0038c888d4333040028cc28d2b333c3c78cd08d27364c1b08d948a2b38242018e0a88f3145471e84791c75145628a89b28c8339941a68e66887f39b40048e6e887b10cc59b843f0d1e0e6c5894433887a19041b884328c831a3c588415d976e05744d5864117711a4627889328d1f2c240468b0a8ce72d9c5b485db0baa0bc232dc32105d909d611f8275044d187e4d987990c3d19662fd866e8caf1b444d446559bce0f3c6f445658aca13b427345638ac6159417244db89b60b92323c7b71361191636489a88107020c176463f9ab2356c2af87f913610a2e398828b09e918f64768a5f11e9119e23389b28c5b26bc25e82ed007e13aa047c303011e0c22313c86710d20b92311c5c105e1187e4a2885f12790f1e1e283c705d9186e05280a705bd18661c6838b05bd185e4d887bd14ce1efa30ac7b9136111b623b837b08d917662eb85d9137d184e45f88bb117222f417885d10ba7174c4df46119bce23046f4460f8fea1fec178460d90e623aa305c7f50fe21fec1788687137d100e20189ac8c130f1c09583a68be726b44d882530f7208dc21445f19356082c0a984d68bc3192c0bd89fb02e9173e222844103c102b604380ad01dd146e160851a8097012c4d745cd8bba177c4df45cb80c60bb2278c7ad09e1172646588c5137d145671d8e3d0a2a252c4d845bd8ce228e433745bb918623244df45b990e221bc17242a1854226ba2dbcbf1180d16d62e185c50a6d16962ca85a50b1516ce4d586210e3916763e089b08b23078c4d5458f87aa26f22c0c601115515ee2c985a30b0d15e671083351c45095e0e682568ae70dec235455f9ab20c646ad455d9bce37a446788d105e1156e3a1874701d9156616084668aaf34b46a045559b420ccc6d145439c96150a2a9ca1f08d115461bd84628a93144472b45438a22395229ec8bb117226fa1b0c361135d137e30f860109bd14de4af8959137d148e23b846a839307244d4851f8e061bf228ec5630a41146e23b84648a1325ac28445198cf219c228bcde7079237a228ace3b08fe38f2289c7ed137d144672783371ca1143e26989328a1b258c284c6050de5141e2b6858489ff26ac0df81e083a7074c10a82f089eb1614522858289e70764178425784ae0bc20f2c1e51355133626689b083c307844d544f18f560b92275c9af054a285c15042a5854a26ba0f5c9ab041607aa272c1eb1355138e23289b289c309a413182de89bf0c6c35385e70bc513764a4893489b7180433444d98636179c31485e289af07ac50381e483370c5c18982ec832f066c4de81af032e19aa0cdc19b036a19aa26ac9b31276) (ReplayFast.packedGroup 6 0x82c0b281e08487090c11344ff840e13fa4acc0c51379255e2a286f2929b244c219494b91ee36ec4a28dcb1bbe37c24a2c86710b6152443584590a86126a49ec93d1355250e48b8008927b07cc2f8493b8e0a0bc249cc7050ac124de60e8c30926b28ec2c549338a5210da498c9ab03c227ec0f342058436081437d440988120fba497c5350e5a1612493c63b088507c64d581f103fe079a0e4c5f903911c96302854712d61bca310c7250c4111fe4ab847f13611c862df852f0b1116ce39085b2924b26b41fb80370501248e2fe86fa8c43188438f463582f227d40bf46318c6a18c4172451f8bfa147a490c5ed0d992186430886305c9247e29d8705123b1bf452b86f8923722f445f82f08edf1dbc48442458452089a0e1c245044d07060e181c105bd241e4d6802f10a104e609c837290f70e241c382de90af05d44fc817690ab02cc1ab833890a326b411a84010501213e01a819902f508964d6883d069626c2111c225044622aa11bc237135921366b38d690abe35346978d388e3726ac31087210e350ace15989ac9043370c6eb44b39b6a362425948139abe35ca408cd351a9d201669a8d489007343c692480187a633e23ffcce319f11a8e6718cfe8d2b1a8c34a47f7988631623f7c7b718591fb660c8c2c8f8330646194495892a301a3dfcbcb17c505760ae8bdc8f7b2f2c5ee47bb8f7637ac42b8dd48f771a4c42b8dd88d271a4c3dd88551b6d1a4e3498dc48f771eec25988211b151eee38688131ae91c3638688111ac11c3635088051a951a8625187f71a6d128e22f87ef1a4d117e218870d1a2110c61e986a119f50f4e1e9843108be128c65543d387a63392218c7bb08621fb463847bb8f761f0462d47bb8f721efc62247b98f6e1ef461747b78f6e1eec60d47b7892a1ee4604449588b612545f9445b82ba116c5ef415d888e05745e64027801e003417e804509c2009a3a7c36110991c9e34281ab0e4d153e3a7854e89fb1d3c27e477d90a2200a27dc85109f51dbe428876e8a17246c285475b92de2002320c98b109d12be4c587fe8923262c3be43659312241a127c365049d01e61b28078849b1244126411d895e04721b5c36b10f50e7e1b58b57073e1edc5b7444786d6111c3208b588dc71b8c3ad48758dc621d2433c86710e924566f28df69217378c6fb49039bca37d247bcde31be923b66de8dd091d336f46e748e59afe12da470cd571ad923666aa8d6c91af355c6b548d59aaa35aa469cd2d1a8523266828d1a9187341c68d48c19a0e3472454c49919dd0f4663283d0914f319c1e848a39876313a450cc39189d227e61d8c509137303c61248999822309a005c00b17fd22560058bfc90f72d5c223436b90f60dac597487b96562d0a43bce5b10ed126e72c88768927396c73044599cb23982051c0a317cd10be0518be48017028c0058be8871f10bc5e740a390f6116424d849301460e3c5cb487b885e2f4a43cc42f17a121de72e843e8a9339342a4475b9c721d6a43ace370eb51d6671a875890d738cc3ac46e39c0e1b8a433ce050dc51aa670186a890b73804354468f9bfe1a3a42ccdfd0d1d215e6e0869390aa36ca25bcd91096d12d66c784b48aab36342aa86931b3515562aa8da890ab208442a8d870d26365a42ac5551b4920866b888139aba20466a388059a661fde69187ef9a1a1c3667b86a187a6338224cccb10931125e657849688f732b423d46959952117a1e9c4a30d2a1a8465383d3196d1a863508cc48d2b1a5466943d198ee0f42225cc75089510d663984348d4731bc21844a38fda128c3518c6d0e1a31f2351c6a319151fb662b87c198821efe61587bd982e1eee60287b997de12565ed845b82ba2f22223cb6d073d05763db815d092a116c5c78b6b088d05760ae8bba8f6f2d54320cb2b167d0dc655f837089772af41b8443f897610fc3208e6a887f10fc73944bb89761edc3208e688f6f10fc73846e38dc6387c28a8e128dc715e471546a98d52387428a8e108d5315e4714468f8d1e386c28a8e0e8d1f15e471344b7896e1a4c6cf44b78aaa36b225ac4b50d26367225ac5551b5512ce25986931b3112ce2aa8da68933126425983d3197d12ce3508ccc89331a5466d4497892e12641e98cbc89331a8466544978d2a336223dc47b092e0f4c65d44978d42332223dc69519ad117e22f847b07a632e223dc6a1198d117e34a8cd487a30f4422f870d1909117e3518c92889712dc225870d1905112e3518c90886b12d421a870d190110d63518c8e886312cc218870d18fd10c63518c8c885f10bc24c80a3172611ea217c15d177d0e7e1cf849708be112c5c8439f82ba2ef21b8c4350d1e0dc4218839f085e1aa2305c7f90c15130e4d9848909851abe6ac8d5b0c7e1b8a293c9ab02b6110a290c3010a4e148232cc6770cb118be4a3894d12921abc1d54275800209d2091c31b06f204a40914573928e18ba28dc9b308ee15ca235c9b3058211dc28d8a0708d5184e28d89b28acb0bf42b245d9917222ec2ec86128a3b0c0428e41c9837e07223dac30914320c2a3d8c30d13be0c1a3d4c587147a1632369c829149620c2368c9a90da628fc36840978126025c1d34465936611ac503846489bf21dc26f409b8642026a234c4691365118623089b28f4311ac4d946cf8d9e26a2366c6cd13511d8636989a88ea3))) (q (ReplayFast.packedGroup 6 0x298e4d48a630d952a461ad833889b304ec097869909b112fe41d84be951f02ac05782de91cb189c31e42b991ca23a215bc2b7057226f2546c45b092a16dc4cf8bd8951720ec41640f381de275c0794a899ac62a1e5028d770aa928de2c48a370b1526de33d89b6950b16bc105894c95072da45b3810492bf257c25a42b99a120ae46854a818c4e1d9425842b79a16342415b89ae85730ae44d74813902612ca529c79d058226c24c3c9b308c6288423444a98952261c4d5417f82fe27540be46f98df2294c37b447f88fe26a253fc633122621c447949338d36151449945758aea2ca40728b5313e2028459e844694fb081c07742c78ada14a434d82c694f7055c0ac82de94f3244c1cd88ea94cf261c4d54a6394c61912523cc290e7220c66188c468f4f20c45238826864b0c944d845f98cee17e433847a38f461e9c17242c78f4e151421b4229858e08a4131824084e305ac0068271005a299a385cc4d0e1630a46184a718582123423649e783d2279c0f04a15923622ca150c9af054628541504a6785be186c3c24a5f907620a252ec0ab14b1143e34e850e8b1f379c6f486550b1d1ade0f981788363089441d89ad0d6e26c20d6c1ad036226f252cc08700cd28d61eb82ed119e28d252ac9ff1b95294612387b0941f023418342eb941e0baa527c53105e1279607489e501d5292e4b2893e949309243d84a458a561d9417243078612285418345cb82fa01042e54a43916a29544574a3f81160c2251ec5350b09105e15082a5082e09244554a3b8d4a252449f400380060c8c1764a3580060bc2519c777096128c604c83aa8e371c6c4d54a2f808600ec0bd471b8e761c6a516c12d02f5289650f8029011e0bb250fc0f7010203ba1f8c3f1081106ce5f58bed035606cc1764a1d86be022c18146238b7e188a50cc0fb01fa26f2509c09905d915464d984770aa115ae2b585888a1f26cc4b1850e941b0cac178459d936216743c44779935615c44c08778936b1d1c4da4a0b8ace0e4a4a5c74713a6276c68c8d2b1a26252a4a2c747128923964e988e48967276c4e984b290b31d1c42c46938976276c4e9837113121a4c6ee455593a6155243cc4bb10f11a564c4869487a712ec4c4837107a633fa23dc98908f5125e4c4849691532624454442f897610ba1c7c4bb071d028e25d80a28d430dc44c484bb0d423522218c4bb13120dc4218480186e212ec4c48800894712ec4c4837109451fbe25d83710fdd1ee625d83710f71117e1b884bb1312117c692415d86e212ec0ae449589760dc424a445b89760dc422d444789760dc422340e589760dc407247b789760dc43db8c329137002c44d489980162262433c74710cd1b8e3a386e290eb1d1c43a46a98e8e1aa242dc74710b523b64ed88ec91d3276c47444b593a612d225bc9d31b0212da502c9db1b7127fe4ed8dba808305dc020817c93fb05a40b582de8e2323e447e89be8e1f1c4438782f093f71c141b749f986be03bc0768087008a0b7a32bc9ed066626f204ac31d012a0bb2192c83b0cad0c7618e8325137909be135826f05bd27de4d58157088527ce4b186050df527c65b485c716cd26964d88d310abe26920f3c9ab040e02840f349ef907615bc41449ed855a0abc4de49e999ea26bc68b8d1913c31d0467e8cdd19cd277e4ed89d31b7e33d44d78ce919fa34646958d3d1aa2359c6bd84b51b76372c4e88dc71b7215546bb8d631a9a34e469489dd9a2634543a08cdd0ffd27463a38de1134e245443a885b112b1524435854313a11a7e37a8a630de5182e34f89a884f309e4305400b897622540058bd9133d002e217800a93b736bc4398db089772e2c5c6812c86e326b425d803906e1274e6c2834b1b05274673188768aef15dc2a08436805702840ac802a939f056c4e6c40f07dd272e3b48bc6939317e43428670927b26ac050893c938f258c436893e847b08f418987b0938b1dcc25849c1938222ca4abc9710c0a255c1cd494392f6250a26cc2e50b72180c26c402b808a00aa432c97d10ca24fa015c02b0f09270e4d98965097124d651d85869243170c2e289be908326c411b86578a6a18522ceca3d0b39168e2d18a3b0cad14762a0851c8caf26a438189208b4726a438185ed0cad15ee2c985a3126a15ea1cbc2e5073617dc1cb41e593561ccc0f28152842b1b2c10a86ce84830904113434b90820d2c4d64841908226c203ec02f0f0901a603e80689383094445549bb80de0bb24a5cd291a7e35444a549b992c6248a15ac2b505d926de33b82f0936b378448a8945134f37c46f985171ba6376a3b1c763096111f61ff847d0699269669c839f9a9a358a1b5c9a90d9a293c36740e586d603941cf49a39a2626866738cfc933f2fac0ce8bec92ef35641948d5a872f0e5c4bb499b8bf622cc10c86709333371c6ed4997811603a24cac4590935067e2198605033d214e60a8c1c8a9f153c42941b983721bf24c9c64109ed183e6ac860f1ab506e60e681b90f0d264610181e4931f179c172498d935607cc0a981e493172fac3428bec9313328c11b8ca4897312e453d878092e318144898433033f067c338494b91c221344728d7b11d212d44a547018e0225c2491c703124525de17285e50bc525d617e843c92e7082c07449718e0e26fa4b7cd511acd01a6034806692bf359c6bd495b9356) (q (ReplayFast.packedGroup 6 0x35e1d180d7074d24964d683411249117e5908add160633d422f4895965a21d444a4b37800e26f259ac2c115c12cce01b8b3182520d762008176826f0d740b14125826e04941b94b2f935a100413f4b2d9c8a25b472348999642303444c4b2b986e1c2a594c9f1164f12244b68aa883a706840e9498f89da263a592c6cb03a61b3a09cc12902712c8e4d8879110761e1a590cc010c16300a58fc9b308ee0b1423142b39a120acc68549f1936627c42304b1d821603aa58dc04305d92b3e6f68d4d1bb6358c5674665847e0b7a331c6630cca270258cca551bbd2c5e4d9837b162b26cc2468612878708d41e14b138fee1a52587c235161d11f60fa847c962326ac1038a8f12612c3e23b83aa961b00e42c249e38616278c1864b0b846a0e82584cb0303662a0c5464b079096250a3d1c2e50f4612c2582cab711d5111e2238b03964e2ca405a4559891a1562580c3670da52bfe5028d0093e328a423346479362191c5368788888f111c07289f116a52bf64d984a50c16294c2a889b113521a641b34afb9356182c35848f191e629ac4784a4593621674522861694d3244c42e88f08e271ccc38988a28e4b22c453488b2809b1d0c3924033807601341424025806600941424af98b16162451b80390e6605da504c33b141126d619187f51369123e123848f14391ed618b80810f692bde0968a6295eb10d46238c5c95e7075424e849f035a05e2567ca871b8d2836506871c8f8720ec3e14ac78c0a22da3a9c753158d251609483a285cf0b9c02b82ee8f8714d43e1444b8d0a19aa09ec13d024510d64ff843487a327fc44f8c3707a2312c4548c611192112c2ab8a0511aa340415c8d1711ee34ac56789448d2b27fc34a4af193fe112a453c9ff114d2bbe4ff83d0886327fc218480193fe200222fc9ff08bd2bb64b18aa8941b299426b49b5941a0bb207fc0a101fe03ba031c06300be05f22fbcdd30aaa377c4da89151b8e25146df86111be111d62fb85e3041a19d21a6c47506992bae3a186050a761a7a574c08b14f90b0e161879d1361014e186805306050af619e82bd067129ce68189e889bb26cc3cc84dc92e701244b94a4d8ace1c8c38f486990d22a92429cc4b0e161ce4429470f8e1e26a238dc8ab14e622b22d9c69713561cec38d8a4d0b652b6e1d98dd290b327fc6e987c1188e317421a8ce719fa344c6948d391a9a358c54385551bbe24543f687f70d2a1ffc4018805102637246ed8df310b61b8c2a489950a861d6442c8a4f9bda37bc3088dbf10410aee6f38de911a22b6a15acd091a160aec15a4767825a0e8a33ec7330b0919e63b389b0899719e433e84ca93af0f0c1f9806d80da0eaa3b3ca4f09991aae28288ec81e726c43f1876680ff01fc07942a3935e0a9c4eb82a28d4f1a9c35582e495cf180c2f14ae5840e24c2571c69d138d2b864d98aa70e391d5e23f84770ead2b7e0ac80268baf26cc4c389a908fe11dc19245d18ba2175c2ae49ff98d61ccc63440a393fe028c5018be08147028c5fc4a0397d62fb45018bd895bb348468f82c30f3a26c256dcde713ce37a256cc73b016626aa416ca6b10592b5e04682490fba0d7c18144378a5610da52dc8f514b623aa56ac9a912921a741b54ad3887a2a4c1b94ad197ea1da45664acf9a7a37c46a88ddf1ace2abc52a4acd978e1efc5fa8bf7133e2f643de483d936220f43c34a5f86ce297a565c96700112b264b1869d128e219227fc4ff13551d563aa8ac7842a0bc2562c96d091222aa561c2c1069e0c2a287c9630d3a248c49d86fa827f000409f843d0a1e26ca560c39b0cd11fae6b18d650e6a351440245138fd6144a555c36d0b192aa63028913115523a6474839c954f0b0c3cc89b08ecf1d9c2ce44e78262139a504c33f137923b63a1843289cf139c2b248e9807226b2451c9ab0b2227ac0f4489f9146227c61e8c3f186a28246144587952611dc23241cf8b0e073c2c241e7837e079a25bc4b711d911ee25b88e8886b10d423d442f885e2fe24ffc0a317f523b64ff88ec8aab27fc6e644998aaa357c6bc4497892e262424c8cf0950b125c6764a05892e33aa2aac555140912d66be84b4950302dc5534a4b8abe26c4307868b0d0e1aba20ec41d135d1cce39989a889d70844542441789d6105a313c627155528d600a8aa8941704fc5404927826204843c68a7884f3086413c4793827e1e4a39fc7951495168e4d5873f1415148e2d189a883cb1c8c0f244d98c6e249a1c3c86d136621cc2914145828a1362114c3870451279e1ec8a34933b279c4d545258d36149429c843688fb0d1c23e407186da26740384429846e10a2039c36d133a01ca3dfc8790f7d2afe41d856910592af603f80ee957714f42ec87290b112ae610882070d3d2ade3c6878b05c92ad64b084d687ff03c44f580ea87f30ffc1fc89bc9387071c4e189a89567031c4de4ab183ea26f2358c9b3094a118a310c5710e761ac43104aaf9af612d2556c87310da118a25fc0b3097d2aae172839b0bfe1a6455244bf816a12fa554c87b0481270e4d9879512921a744e14aa781720b7a552c5e90bc52a8e45e8775115d2a864e082f08f2704c43c9877715012a7e4f68288953b26cc2538466897312e44d94a9b92a61e0a54cc77512e20bc2525c9490d3a292a54bc4a9094e1e9a54ac4d905c92a4e1c0838305bd) (ReplayFast.packedGroup 6 0x1a846b28a871b8e269c44a86a9044205ce40984b302db157c697403396ce2a0c01982ec817b2d244d580bb136602f416780bb169226ac4d981c5151d02f61f18275038a2a3a05dc0bd19be26b471789b3169231544d583e307be0f9c1f483e503a6110c4988591167a084408980771352304c39981f5088e14d444d88790696028c1d6817b16a20adc36582151842227c57788a901760f8c1f28b4903a626a429a83e907be0f9c1a5817b07d20f942c88733126201dc08989b307c6261c23989ad13560f7c1f38913059a11844b6848914c6215419d860512b221741e940bb9ade20ec12f803902da05cc2c284f50b062fac5e38acd0ade2d4c5a7895b09fe30745ec8c291656291c3de873918c231742db8af1086a1fb45028ce70fee230c5398695169a1a8c4698d1316aa34fc05d832d135d02ee14482d91a5e34e46a988e10176244c3c884cd032a0694302866a817735146a6884d155e12dc05d89590bd2224c1b385d6817702fc05d8b671ab2117c6b18805150e204c2aa8dc91bc2269c48a88750a9226542a1886b0d520884207851719e61a4c6f642219ba6376c52741d3816a02f45a489ab07c60f7c1f483e51076074c11081ef1145074e4d98113022226740f489f108d226a4399879d08fe11dc29a85890b0a080412981d30d9508865a489ab07c60f7c1f383e5044204b44d4853504f62d241f483e51145088641d80b5135a2d244d583e307be0f9c1f283ad04421ccc0fa81f3135214d42c2803904bd08861f28b4907d2228a06bc86b0a85034e5848a6b044102f63058b4913560fa41f280bd03de228a05ec0d7135214d4096860b13662d244d583e307be0f9c1f284230e6605bc0fa8281050a02f406380d3137a04442628a6288472d2430583e907ca228a1a5c12d135624c42c8811300ee09ee399816f03ea034c12fc281050a02f4559422190761e445ac40d3935226cc237846901a6298c4aa83aa81af26cc1f2860b07c6035c4c3847308ee0f7c5a489a902f614d44d689ab07ce0fa4489883b044220ec4d983e50c160f8c4c3847307be0eb45a489a90a6a26b44d583e7016a097c39981ef03e6161401c8285065a26ba12fc3e50c162d241f488a28443110c4988591022601dc39982210c160fa41f28591126201dc4d983e3130e11cc1ef83ad135a0cb44d74221850a0a2401c802f069605cc2c1856d0ade1a645318afd05ca20f41298615043a076412f822111262c9c1d3895913e202ec26083730c0e0ec44558b3904f6108c3fe877d0be90f4e44588b281af0f7c1f189a902f6035a1d6c9b308de0eb40698468865b104c4f642ad936611bc241846883f711bc23989bc82f711fc4aa83a281af1e4441d87351826226c1f283df07c62d244d485350c16337c4d68e2f136631544d583e707d2244c06b8a6b11ce23740bd883b0a6a26b44d98925104a07ec4d580b283f724c42c8811300ee1ccc586832d0b0905ee6b7817b0f2220ec30589ad016a20bc4d78713014227342c28589034200e414082d9107a094c33c87c503f505ee22189310b222cf4108811300ee1ccc0fa844710f2028c5a88c21113e2bbc4548b5916a6256c27f8bd918522f8439c8a630d321a6c61a8ad118962d3c6308c1d15e2291c5028c5d086a339c6818a7311822d34469817b0ade0b941568285051205b40b982d9107a2fac5e38d2f064a1f9c69e889311ae36fc1d3895905722b6c05f8b670862117c1e98d1516aa34e46a988111ace358c5578a8714aa371c6ef89a71bb6245443a8549132a150c43586a91bda067c2ae417b8f2220ec4d68af90b0a068401c864f050205ec16c89c904a619e206bc79107ca0f7c1f189a907ce0fa406b86990d362adc4f782e5135e27342dc896b16ad0ab64d783e307be0ab43c9895896b315a4424882e96af1ddc5544b098f22212455f40d78f220f941ef83e3169226a429a860b135a26ac1f383e9163e0c9406b89ab0165035e4988591022601dc39981f514c6224c1d380d7018a282414489ed135d0cb601c80c705020cb4504846f08c52a365908b088bef2cb42fb4859965a2b7442c470d96422c0c54644b395ba2c0c59089ff096626241b884bb0e1a35ca1e8cadd165a0f424e8cb2d13a1252e56e8b2d1295277e5968add13bd1a3e56e8b21160627fc3a384bb13b6274c4c483710f761a3a349cadd16422c0c4ff869290072b7440143d396422c0c4ff83d291a72b74469455795ba155a350cadd16062c844ff86a088632c0c590843090032c0c590880089472c0c59089ff09451fbe5818b210fdd1ee65818b210f710576581815c892b2c0c590849488b72c0c22d40e5960603922dbcb210b6d1ede5908b030f6d226e590889a80172c840058c0f184d152659685488a872cb42a14b5595ba34a25a8cb2118192d3e5908c0a969b2b74695434b935a0d2c1444b0d935a24945868284969716e430188aa969326a434b8723130615c431b873b0e3d0dbe23f846484030dbc1004b47936611bc24087a085b30b642a84b2584a62c925a2c50515810d2e1a58b0c968717ec45f8724953f282454f493b8e0624ea5a0c02f004d2cfe1a582808da304a41b9421792d62aa2100c6cf0da211fc3b341fb8402191410b81fb0e492cee09a8372967317ec10088b1042e191210dc9830ae21c7a100c201043622c24acc3a712b2)))) (q (q (ReplayFast.packedGroup 6 0x3441ff424b935214b441d86d30f160e6a0e9c63b136626ac4d6891310e6074c16684a70166228c03b81e103ea044c302840114522e6c4f888f5090225b44598883135e099451d825f018a05bc1d041d3953a21cc31d89b3135626b448981d3091a022c103883b080228a41c0838317362c4454788f513de1e9c41480db08aa0d842b68303011e0c2453e80e900522924124829b0496016412682ed084e04ac21280c50741074e66f8bc7071e028c44c8b511826308444f8c5515de22a454e8b5301ca2b345a78c1d165631845788a051352291c62e843519ce340c4608a73169a234c6b788730c7638bc4d989ab135a374c4898df910762e6c47a89ef105215b45248dbf03a60d741c88de7061a22245aa41d3936618ec54e8c551352304c5a980e5159a2d3c60e8a4718ba10d44d58b9b122621cc47a89ef107620a42b68a491b7e1e9c1b08c291ade1ce46fc8b3d13660e0c4d58381151e26b42008cdf178e0e3c051889916a2308444f8c5515de22a45a980e5159a2d3c60e8b2b18c22bc45028ce71a0623045398b4d11a638bc6e98d45135e33d4444874116ee2d545498d3f061a021c6a88de71bd225cc470884d07ae23444678bd905722abc57e867314aa128c6ef8d3b122a35340e94a49907626a429a887312aa2234448888f0eaa0b0453187c309621ccc51188a3089229225cdc38307022a3c4d684010c761e2c4d78b7715260c041cd4a9d8c7626cc4d589a9135a1004514838107062e6c16684a715022a745ce80770b220444240873303ea14d45cf8265135d2e6e5cd89a89743111c49e8b3c973f20ec47384f486bb07cc1ae44439356186c2214b9d935602a42214b9b8c6620ec29a86d304ea2ada2bacacd088e15d426c8b3c973333f435b4b97820626f25b9c35716e52e566ac8d5b17270c7c19389bc86bb00dc1ae4b9183262f625c7c32b05d92e3610184e49717318457847198d2e1c8c38c4b89865226d25c3cbf5169d0a36146828094eb23bc53a88ea970b06ac2f04b83967a2f1c2db870d131619ca09ec15702792de62708b78970326ac41480b5040e114a5bfc2d116e52df6040832906092dee55b89ee96eb1c9c5f6452d8a5a2dd25bcc4c1146a0b7a35bcd1316a914e601b86b68427084c1f5428d851a09fa290c5390a412dc66238b7096ef26b4134821494bf15b452f4b758d3615da1edc69b07b5277e6ac8d5b0efa0c9c18f81ac84c30aac130468d9b7e27a45a68d3d1a8a354447082b91ba61a344ef8b551ab2356c4bb830d0ff60aea5b9c08706052dc667e8c5d086a339a5b7c9dd1bd12db6381861c96d716dc60f424f849e092a446c88f111a18525b2c5b70fd92d8e0cd808296c30d544d74b5f9ab2356c4bb89b48eb31d642a14b5d8d2a2a1c3ff880302d92d6e6748cfc936b1fec4da44db8736136a5acc7ed16252d5e5438ce71ac633f45a5cd4d1693344c5aa8d388a6f14dc49f495f92be216259fc19f13352c362d08588961326bc11c82ab054902162468a8f01160b3c527808506052a8655082ec95fb2fac5f681b3064217a2571cd45186a214c6308af1140a30c462388c31a02317468b8435169a339c4698cfd12950c366a28d3f1129020e18683090472020a56dcc5d08692b4611f8302956726b401a82b1050922566a888e1109a0ae455788f714aa377c6f8885b11292a8611c82a489bb26cc35384dc953f043c4de4287850e26b2527c23f044d28ee4d68265153d275602984bc8663217452b896713c90a264d68265042a00bc1988280850f0a244ea828693cb23f4388853d12ba22ca4cdc99b1541250e4b3894293bb0f5c1ec82ec82db34ec6a687eb02da358a367c60315490f4e36786cd0e660f4a1a0c5fd11a222b202ec445098201741d1402d92922b8a013c02d004d0ce6166834101520ce24e4c08b13c9269e23f817b08c604a416a480192a6253c4df445f9002117c40189a38e8233724bfc86d12fe258451d41b98e0a06e212ac7ff100508ce459822d116225b4119846b0f3d08b612a822d1161265634c869b05c91c2661e8709187d01de0f080770b21264609783de8ee706942c147638ee61d8a2ffc5ff0bc5256e4c1873b0e3d24962f78a628a9f153c3a747558c4e26a225cc9a90a6a12e42c281a10ea9239e4d6803904bd05765ec815c91bb06842c4488999ea26bc4d68cdf0e82268a434c56f0c4d204e31985ff10d11ea64d9848903861e1621e84608d2720ec2c2415d82ba1a4a3bec97705da1cd66ac83231ab51a4e2db89cb0e191a3667a89af19d233f44ee40039ab2356c4bb80030c1d19e639981e88cdb03cc33c45f58eca18522f4c6850d1a0bc225cc4b91359147e0ca81a50cd914764e485f902f912e63d4803909672cfc2c444838e621ca44df446f8d3a258c25c40bb935202ec4a4897d0f322b8a218c9ab03de07fc0f444239002200a1f4cd59063e356a1f3c1950b050f7e5a582e487a704b40be43af8a82147a1d6c56d12650d2e3e98b2284eb1a6c28e40bd88fe13141d783aa817726cc5a489ab07be0f9c1f480bb038a02f413a84c1042a26ba16cc95511120c9215bc765064909d605e89b3169226ac05d83e307be0f9c1f48275135d09ee46782f084eb085413a843c816326b450489bd051202c419c4221935607bc4c84215935a00bc3c28295050902f605e89ae83a7) (q (ReplayFast.packedGroup 6 0x9744bd82331b7e2b8c614848d037e081c4f8893105820b4416780af151e34bc53d8a9302520f44126837284ab16dc42c424d826a1df2119cb6716d217742ef885d12aa23c444789e50e221f0c2fe87f30ce5034641d8535135a10044d5856904aa29ac126882f01aa16bc2d881531299021642e888d11e1020e66f8bc7071e028c44c8b511842227c62a8aef115233d44d689af0e8223245958c6115e228146808d17169a234c71789b313561c343e08c4718ba10d44448b551a7e3544470884d155e12dc2fb8a8702da05bc34a87f70fda30a424681bf13e20b0416882cf1a5e29ec69c84311a9a358c6ac8d5b12ee1cd41f4832703661ee45ec8b91083e103455881e8805726bc4d6840100ee26cc4d589a91226036c2548a07093a0d7c12a825d0f1e020c01b81f300561b24050828d018e0a54068835307fe076c101808716622a4c2124083922601dc4d984a904ba020c4d489ad136601dc20084a904aa26ac503883b0a6a26bc6b78d45122637e442e895514ea23c4125878f0f16223c4468ab70466093c3e182c10d3610dc2248a23141d020e6df89a9135a100412a8b53135e35bc7178c5513561ce46098df9167a0b644d9848d06be281c41d8535135a1004489878f1566011418d8013001e005c0ab812907062b4c55b861302720e8c0bd81350d3615b421b84410f0e020c57c86eb0109097641d88eb105227bc2b685b8810b0ca428f89b4808b081c246808507d6011414d84c11439095641d8535135614b42b486d3157e1e3455b85af0b4216c42dc869915ce25340968153127a2be2127c56d0ade1d52126c9ab0ad220bc27585af0b4216c4498894d014215ac0a9867884971a64367422d82560f64100c3a714520e820e9cb3d178e2e0c2db8005151905be66f89ad135e33d43a0825482cf26b40e281c704de0b342008289087a2a4c5274077936626ac03b863b135e03564d68401038a071c27080d5059e0e0452740d5838a10f45478b768163130452740778c7626cc4d589ad135202c425480d5059a2e7429a840113e2044424080b3114601dc39981f5101220942c288e704ca26ba089c8c5124103564d589b3016212a44bd88e311b618ec4d489130a6a20ec451873303e603540b78113016226cc25488e30c76228c39989a90a6a20ec4d581f301aa26b44bd81210ada20bc2c28589007209740d0840709ee19043a741139b7e2d4c4d5863b114607cc59e844703de07d439989ad0802337c62a8bc7071e028c5a88c13184215d45a78c1d165631845788a051ade26cc44c889f15de22a44d487391ba635146fc89af19ea1d0468088c31a2e2d344698167135e0d7c4d6874119ea26ac31d88a303de07d42008e2f1366315466f8df907020e0c5478b1112622ddc614811315261304571808713e219542c7839b164e092410e830b15860c7c3cf4167930e11fc23b8a631a5e094c3c3812d1a7a354447082b902ce02d427f89311852044c5c889590f7a0fa45c1895e82cf26b441785850b12096c0b3803903421d3c4c98406831708b4214416f935214d44d9895514c6224c4458325058227c44b6820081ab15a4586882e818b23742c240b18c7626cc4d589ad1352244c0e980d5059a129c4c3846108fe0444240896d0a6a100458f847306ae02cc451807712621ccc41d85d70416298c3c3812d112618141d389591572031418f808d016228ec210830b04d610ac1248091049d03564d684010c7626cc4d5883b031620a405a856d02de00dc0f98b31073600044d789ad006e2ddc14684c105be035452e416f9226074c12589a90a6a20ec0c5882913de15b42dc88f5049a18ec39c8c131bf22cf40b74425935a00dc20089b316ee0a34260834503f626f424084e2872304ac4ac435d91a2279a186cb7d05d905be6df883b105202d45a989ad080235bc71789b318aa26ac4d782d9091a2e0410383eb052a0a6c14c8285143a05bc2e783a285b3337c5e3838f014622645a88c21113e2bbc45480e5159a2d3c60e8b2b18c22bc450289ad135e1d044618cf51a02345c5a688d31ba635146148a4718ba10d44448b551a7e0c346a88de71bd2238442688d1119e0ae4557867305b109364d58883111a11ac4b682018c0a22ca0c5c24b1ade074c31d89131bf21e3c46f818b0f1608043c5878f1a8a244c6fc82330ea908061cd8dbf135e0d7c4d4853516a626b42008e2f136631544d587391ba6304c34d856d086e023412689ab091a1bbc10386f10dc222ac1008ad70e660b3c45184e5151e11044a2424d849a337c5e3838f014622645a88c21113e2bbc45480e5159a2d3c60e8b2b18c22bc450289ad135e1d044618cf51a02345c5a688d3080235146148a4718ba10d44448b551a7e0c346a88de71bd2238442683d707b20ae4557803305b3295438689d10fda371c3fb8b5c846718444d4895519be2f1c1c780a311322d446098c21113e315457788a916a603945668b4f183a2cac6308af1140a26b44d78741118633d46808d17169a234c1af883b0a6a100471789ab0e72374c34d856d086e148c0468233162a1bbc37882d9116508ce6148a4718ba10d44448b551a7e3544470884d155e12dc47b88670a92124c43b854310d6216c6f88ddf0aaa2a1c0b688030ffe1a543fb87ed049a2f1c38686050ce622f4119424d967a00dc3648281052a) (ReplayFast.packedGroup 6 0x26ac02e8077026a26ba03bc05d135a26ac489802b1366177428f883b0a6a18141d685090bbe037c2548077135a100401b8349051a26ba03bcb2308fe01dc43985b9130e0bf421e84c10841037e1cd89ad080200dc12e878f0f1a2adc14085b914fe0d240c5405d936600ac2ba802f135626b40598357094e0b3429a8913075a14241cd805d057a09944d7405d80ba037c4d7405d8c0a25ac4d5893104222ae44b8834b0a7e266c23f8aac805f00ac28489b3135601740df848d122600ac2ee883b0a6a068410389b3037e12344d68401058211ac4f8887307060e042548a8f005e26b420089b30602161c53d8100805f29e43c789af050a0fac01782950b0e0a1c1718a58834317f4167825713560b3c1688a7b037e12344d68401107614d4090856d097e2c44451838302521ccc2628af90b0a17cc0d0803909fa101a12bc369059e0b4453d89ad0802095c0578b77135d0da6588831b0706178c1b445fd936606fc24685dd13e212a41d6839b04ba1e3455b85b90c0229fc0c587cf0fa222aa2f1c4c50f962c8a27ec4fd0ee112fe16782d114f626b42008257015e04020c5c72504da26b4200883b0a6a2c8c3cf895303161dbc482410196ee26ba02ec9ad122600ac4d589b30bba100441d8535075a14242ef805d005614241608477097d0176591847f097e040403b88730b72261c17e805c8bbf25ac3e587cf13220da2284c96b0eee21bc55444bf80560eb44d589ad020201dc4398aad0b72270c0e282fd05be10864d78263149d01de1d6839b0c0a25ac4d68401107626ac55487d90fba26bc55c836906361a6403b8381151e24c44e18a7b01a90da655b82e50ade20ba080c02b075a0e6c302896b135a244c2ee8401107614d406d84a9093a09743c7878d156e16e41ef89af06361a6403b87250fb21f7428486f70bc60e0425f8ab906d21084382812d0d7e27e41d085db13ce0f542c1810111cd177641d885d12d60eb455482150fb21ddc434882e8b9f20b44174575936626ac01580d3059a15ac24682328ad725ac2a387430c0a1a7a1cfc39f0969158e1f48b370d5d15665668b4e8aab34545aa45439b8e15544e84135894e04d2015c02b09fe26a228fc1f302ae2cca27fc6970e4615c427bc63712b50a6639c8c46850b0fac14a829905090cc6137807c805726a4015833089d7188c2b1858a89cb091c4ea427f818e09fa263cb6902162d9a113c377080210d41138b78856726bc6a282b312950efe254897d09850ec61af8b7e844f048c09483b1074d08563c6878b0c4d00ae4d689ab042a129c166802b077e0f041dc848916e6089c4d74215842a26ba251c13b14bd00ce0bc8a2d0065085610a802b077e0f041dc848906be2dfc11389ac88df0eac4fa83a4844f11bc1678263044d11be4d48535091226ac53d843516f210f41b984c508ab228c0968032886f26ac050803715be2de40e289f6886b02bc5a04215842a26ba218c1ad05d9085601583bf09120d7c5bf84a91356281c1e089131076085441489ef04ba02d42b6863b0b720e6c47a80010806048c5bb82de842b0f041dc878f135a02c4200812316f202bc10a442b90de2d142dc415188fe11dc30a413982a204e21c8c0fb01fa0e44263442796ce04360868a9e884b11fc23b8b24884324ec36c86d713810e4e391871914c20e4a0c3c2e5030e2b021e8c91f12460bc219cca4106d10cc64d9894908dd0b664b68963053726cc16689f0834b08443384195834a065433542899bce37a42ae83d907ae196a135c5cd0b05029e4d5899d08a6029c21e425f815602bc547812915a5095e22a8441128a130212ac035165d093625b8858846726cc0df84a713e102c60ab8159016229ea0f6c02f0509059e2aa8dde826b0d541328338805700ac4d487230d2e15c431b895a816f07bc0f6402b935200ac4be802c80ef180c2f18aa50ecd00ae4d589b30056129c1668077135a26a448989af06aa099429a8401016e02cc42a883b01be0cfc4f88931022212044b682110416080c219897113da097c0258605054a00bc55c867104922ca445688730432095c4d3878681bf26b4132816702b2011205bc9ad04ca0d544d984a7067a0af448380b7008a2a4c58f40d18d2a2bf45b287f6810b06fc2ac40838ade16e2022c1c7038a10f454980b080671ccc531402b99be2f1c1c780a311322d446098c21113e315457788a919ea26b44d78741119210046b780771c5e26cc4d589a90e72374c6a289131bf214d441d802b01a22d4c0728acd169e30745958c6115e228146808d17169a234c0198b3d006e07cc49e828d03ce2f641a48c29148e1ef4697808518ba34f46df84351aa22b8c44488e11bce37a45aa82b9119e23441eb83d9109a2bf40018aaf04a900ce60989a9136601dc4d7802b01a22d4c0728acd169e30744d6874119ea35bc7178cdf178e0e3c051889916a2308444f8c5515de22a44d587391ba635144898df901062da45b385d50216176c2ae82331bf2351460989a90e7235bc01589b300ee26bc0688b5301ca2b345a78c1d01062d9c1af89ad080238bc62a89ab12261e3c53580330f162da45b385db0baa17742ef89a90a6a21744aa891b11e2092c127889106622adc459869b086e1b7436640339b7e0b640df8207008a24c4009800f002e055c09480df15a62c2409a80328467))) (q (ReplayFast.packedGroup 6 0x1384022441d8c0a067c0e5c6f303961bea139c273149d0ee605e879913650a4e05e86390c660d9a134c4a7008a0b62113c9ab038e02ac498420592c6181428689f3033e072e0e5820483db085453a418b83da062c34b89a8831726a427f81ec81a31ce461483d30cb633f435b8d39109a3534557818b01a2358c0aa814b0c1d07b605e89ab0dee26b43ce87910f3212241dc8377080218244d7829303da1c4c5038a1709120ec411341ed935a09a40f64293852613921dcc6f7017a1e5c3cd839b017610741dc84a914ea08544d443b9935226bc37b80bd0f321e5c4d589ad0f361e7431382fd07721c4e24484610f52071c0e284e08e23084456c89308b6f33a42db8430844f089c0ab8b788e17307452346f7817a1e644d946ef935e33d43a08b988d170b5c345862889ff1cec31b821a8013211c4b48745001102f605e84ff135102f605d80bd135d081645989c1040a0bc2218cc29086103466b187eb0e6a03444014493892621da32dcc1d0cb5086e391821a8dbb020407843fd87fa26aa213c42716d10c7e191831e896b358c25a424d955e093236cc8a50cd51b5e5428d008da7359425a46cf89822962298c1f9039a1bd437e896d0c16119a003c007137d0a5629882948d9318140cf86710c3e0bc221bc48d147d027604e843689f31d6c27c45ed8bda13ca35fc6051381116622c849a8d4b26bc67a874115c51a564d586a50e461de233cc5fb1159196e6738a4715b5187e3408683137d180e025866e8c0314cc29f85608bfb28ac23145e384ca2a422d1c435045210f21fec0e516a61c8c2d1427f935a0ff413f45df81ca1ef22eecd1708a9174616685d08ba71a5c52645d189121182218c9a918261ce45ac431f86520c7c21843b387ca0eca2d9c3e5076511a65e3838f0146308422387bf17b21ef41e98c1d186e1c2c005889f1716125c4648a851a02345c26b8ce719fa1adc25c83c11aa2379c6f488e1109a0f5c46782b9155e2bf452a87b913a22c4c6e387ff150e200c09f4437810e03c2205c04b0cd50f0625c8894877b354c6b341af97d606bc5f643b3876613fc4d443b3817a26ba1a2cb7517d5034606887fe820329ec22940f392ca219206acbeb0bd22fb205ec02f077a0ecc1dc840b083200ac4d680d5020225f42548401017a00dc1468345135a26ac05080f3038e10da079c9ab08d224c410181fa817b00bc05e810100560ee41d980d5135212a401783bd07820ecc1dc802b01e5128e00b801315a5048609084a284e300440078270892f229c24b458795de125a296c8a71151139e57788a88927152424944598a92116226bcb4d11a512e65a68d3e88ab2d3469e442f885e2d42051c0a316a111166318af087a72fdc5a741df83be2bca1b5c36b07a510b62c389b2872f1a9c1cb44118e3226aa1dfc74512850e4e1c989aa83cf079c4d543ad8242139a098c13114150dce3cd852c8497218c12542758d32204a04fc52904e9009e04f802685ab1d3458342858c161c4a12ec5b313550906025841082db0924216413f82da2692079c9ad135610d429a8a6b12f225ec06a883b027e182c4e181c5087a13840008229146a1114237824f12aa03cc534861711f2100c3148729097104fe29a89ab098a04fc0ab83be827f228c3998a63025a0dcc1df4101935204fc4d680bd080200ac01783b90766035408089ab077a244c13280d5005a0eb421a825d14ea080409482d513e2090421e425d8f161e340d0c5b90ba104fe4d48913017a09743c6878b005626b4200802f07720ecc06a83ad0ba502f6015802f07720ecc06a8101135a18ec3198639017a29ac4d489ab086a0ee41d983bd0a6a03544d583ad05ca00043c9843d098a228c200873302472bdc10040bd935a00ac01780bd135226b41dc83b301aa26ac1de83c10c7218cc31d802d075a0b9421a813f0246135a05ec9ab086a26a429a802b0c7218cc31d802f07720ecc06a89ab12260eb414281a105ca2adc2018793027e080405e845489af0b5423040d593662584436897d09ae187c06a443582b210d2080c9ad005626ac01784a709520ecc1dc891302020974200878b0f1a17742b682851352174617286270ba11776489825d0f1a1e2c4d68401005e0ecc01589a91266174e313828505ca17461008699025a2b9a080c60512d626ac253883b0c7618cc31c81010ba202d42b6880f05ca10043c9820107562c3c4d4812d08fe14d43c38a630f921ccc55c84528ba320ec25384a910522adc49989a88aeb277410044fd8fd20cca017c02f0ae200bc4c184fc81db00fc08580ec89fb00bc31b89a90e4613f22a2cb6f1bcd150e4638de88a1f314c56d44fd8e761a5c38f44bf9bce37a44668de90aba174446385d281e7255407943938d2e0e4a06ac47f08dd01765498462805f00bc4d9886d005625844d4894912fa135a017c4bf005e26ac253805d02a6082c0f080d5135d12fe01789ab016510862b6856f05c900be015802f10da25f439f89a8805f26b44d5805d02a6063401781f3006e18d2017c02b01a600bc4d4436992ae143a1abc39b08a6151455c42e3843222b214ac7e70f3d0a1e2db87c0850b21c45bd85b884af29ec0f141a194fe2adc47a418b950e150a080c5cf00ee2a5a06fc9ab040e06fc49840778ada2ada02ec05d005621b44be873f135101764d489b3135a) (q (ReplayFast.packedGroup 6 0x2c44f8c551716125c6098c1d148e2b6c54289af0e82230c6df87911a8a1e647178d6f1bf2374c47585b90ade038466f8ce714e6135c37784b9078235446f38de911c2213446888cf112e0ae4557867314aa27446e38a87027e05bc218870d16a61d0c2d5869e818700e433e40b184962adc53a402f817637e4066802f0f3a3154002899f178e2e843df8b8718520e3c0518c23186a214c5c589a9182630745238adb150a1ce4005889f092e1e643c88a6d1a8a030c59e8535135e103420f8cf51a0223044f484d7135a337c67386ef09723544470884d01b626b4200841f1356054c0c98191016210d4113873303de07d42728a9309ea1b445a384e111cd036e3a0899f178e2e843df8b87183a26ac0a98c5516a6082c0588435044e07bc0fa84e5152624c42318b47016611dc0fd84271ade34bc1f4870d0499030e00289ab02a607cc0c9818d131a030c31a40d19a2e135a066c9b30f3200ba064cb130e7226a2063c6a102e500be05d802e817f26cc1bb848909c502f64d487ef0e722c4a022c0450f361e5c1cd40b1935610d427288a2808b02ec002802f083626ba002c005008a1a5c4d4404597b202f40c58005008a1e443cc81b70f2e0e6c0588dbf135626cc2538d6f095238bc6a28c5507ca37e448c8dd3178e0e3c5f08c290146002c4d48c130e721a6461088a1156e0d9c61a88ef0d56312c2018b531716039424b87bd07a630745238adb150a26b44d78cf50e8234044648d1709ae0342058c9b309520f940db891903da26a2022c005008a1a5c4d440459352062c48c80bd000a06dc3cb839b0d320d9c355860b01762adc3ce87990f2226cc302804510e618344788979080606844f8896d158a2704459816d04da1dec1b28904808b02f4002860b0f3226cc0db80bb0f2e0e6c4d78b53008a08443a287111ade158c4d64045817a1e74002860b0f32118c4d9818b123206dc05d89a90f2e0e6c34c8ab706ce26bc230896d01b62d4c239811106be0bf453689ab0c0a2b040cf81870d3e012c0af808d008a0ffc0ab80b11ade207413980b311de0b7c4988a590806080c1b68055017e09944d640bf90aa02fc06481fb12b2162c063812b02162a82058c9ab000a02f453689a9008a055c3ce860b0f32118c4d98bc7071e2f645f0818b123206dc05d8c5518261ce461480a3184230d46258b8b0016228424b8df90f2235144d78cf508c225b406d84771a5e03943de83d3183a291c56d8a851a0223042ab84731b7e04441af8e2f1ba626b42008741016211cc1af8cf518aa26ac14b84e10616089c06082030b1e07ec15980cd19fa2fac2db40b1961202c41c88a5d03a60db4218858b19d2042c67e8289129506864f8896d0a19036e3cb839b0a1901164d5860b11460a140f98a3c800b001439d80bd0f361e5c318821b1351001605e83b91356011425387991c5e1e446a2879b0952062c4d68293094a10046b78df918aa24646e98bc7071e2f645f08c290146002c4d48c130e7207b461088a11b7e30d46258b8b092e00143a18b5301ca1ef41e98c1d148e2b6c54289af0e82230c67a8d0113d2135c068400593521ce46148bc7071e028c6098c21186a312c00588a118aa2e2c24b818b0772011425489ab094a129c05e87970f362464149843319ea26b44d787411192012c0cf81ed1b7e1e6471787911a8a10046b78df9093a036c3ce8dd317b22f841af81a110e616e42828b5301ca1ef41e98c1d148e2b6c5428d011a2e135c00288971bd20f043778cdf19cd00164d4873918522f1c1c780a31826308461a8c4b001622845c5849719ea26bc3a088c9150a340468b84d716a60d7c6df86050de61bec046870512760ffc2ae800507220f040e9865b0ddd034666f8ce70dde12e41e08d511bce37a447088d1119e0ae433980d108d234bc59e803706920a320d0c433135e1d0467a804b033e07b46df8d451bf218146e9841d11d6249c4b6878f0342337c5848ab3140a0a246808d1709ae0f043778ce715b6291c60e8b8715fa06cc4678053049222c2022c0bb017a1e6c4d683b9052626ac48c82690422089c2fb8d6f1032207438888eb038a16e413782fd008a26ba2fbc2690e862d4c1dc82110e8a02ec4d68293135e158e4d4873918522f1c1c780a31826308461a8c4b0016228462a8b8b092e2f645f080e50f7a0f4c60e8a4715b62a143a088c3135610d41138df9017a1e6471787911a8a1e6c3ce818b1232374c54984e5168e27c44c3893112da12142398477014234bc0e98557086233a45398d0308aa3544470850d1b7e0ae467a868d0dde33f44bc8d39109a0acc6a68aaf1bce37a432a85f7118e158c544450d8c0a217410a8a69110622ca134c9a9017602f4536879b135a0ee414989ab123218142198671009614346b78819101a207c40e8b61077e23ac47785b904ee0bf4282815f135e099409a82690de61bec29a808d0e0e162c2c283ff0e621732286c0bd031624644d58c5505260ee44d680bb135e10cc3cc87910f3a10d435285050a191a9621a89a90e7230a45e3838f0146304c6108c351896002c4508b8b092e37e45ec8be116a603943de83d3183a337c48c819f0e7238bc3028dd3185213944f8896d083a1bec42e87051b7e1574352465b886233a2272c1c509c914363cc879b0f3a0d9c2dc831b083a25b44f884e5838e) (ReplayFast.packedGroup 6 0x24d42c5455982aa1c3a293cd590fe2356a18eccf5135e009c46489a3140906d60da831c858726c405d82370c2907ae0a981ea81cf0b0c3cc80e713c5143e161879906160c5c4d844f7887a1294293440586161ec4046896d0de50d3623f878686272f643b4822e86070a345c54299840602da10dc3750c1107064b1869d10da0514348415d88fe251c4c340f782ba1fb2073c313136102c63bb87a2809b07d424e8405069900be1b9883b0531009e4608cf51a01005e00b8b5301ca15640e0873b0435005e00b800d002a02c200bc027001e005c05840279352182c0178743178e0e3c48f80270c16159c39184f6804f26ac0e08559088e2e8459e8bd903e602845f08b8717d62fb439380f70c76143c22980e7135e2fb432f863b0c1601343a1891f17d61c9c0408447167a18e4181802713590c0e3a182df060600042a9854109b503de48980f683af15042dc40f78142182c02689af06be03dc04087430866012c2d480f50aa6075c181802713590c0e16f84c115a100be3a181bf005e26a211fc35f011608fc1814581888e1ef20bdc79f046e05ea208c5710821086e31b860b043626a22bbc249076226ba287c6670cc22f645f6822e838326ac62a858115b502c6305843d038226a44d580b10ab1070621e81c10a1d106e54184c7171e19ca0e0c1c10aed08be5f08b86833f20ec2b6819e80471b943738668804326bc010802308350826011801d045d07fe0ff820913791bfe4578a7711591bde4d9848906ee11aa318c2670c611b7661a8c4a8da325b435ac85d122622ca356c5fb121e1a0c33a441b86aa106a26ac9b309aa029424489b108c220ec16185ce878314a41e040e181c220ec3c683670b9d1a964898ac6845f066c11782608d4320dc2e740a5936612240524245847e091234bc12d10ad118e23f8462833300d40cc8178890f121c4d9469589a626a2346cab70cf119f648688f911e119e64158a6f105119762f7865c883726bc132841a8cb726c40cd82928c9b21bc52d403d807a2c72318c3f3139912ce4d68349006e214220ac3f3082a0fba0bbc4e5096500e601c864d02ed18362dc8ae68c030fcc05d83ee8bff2be44d64127824e2cea1cec78d073917f609582ec8bef09241238aec8ba726b411a825489a32a4c16f84c1081f08ac52742a38912134211dc021004626bc13384bd0476103c15144c98a0619ec26441b78412104c0db45d191a219e22dbc5eb16d90b5e49d82d70c020bc22d9c211041625c22c8c06f16351636051842f10f22f645d044dd90de1e2c47a41378f161e3426e411f8c4a21b448988f28233047c08c874b026d1616312891311e116060df85779352304c385437982520de41d34563840e27222a9c96d0c0a1a7a2a8c1c50da1151e4b5841c847b1224160823c8a8726cc21e855080f701ac03d80668a6f11fc49587a08a57244c3af448792c2121c532871c8a1b26cc2fe846689ff091c1af830e89eb1894155409b820a026a279c96d09121c6a272c58d03f300e44d641878902061a0e6c1f9039a1bd2140c83d046e0a02088ca8f022111b61b2846c892b1ccc3918590885f10bc5f580a3071e2f1c5008bec880f100c48241d3935a00e4203412f825e074a126c495049903ce3d280f28567056c15944d78d3a1a5c57d4193832626ba099c00f0265044608889aa852b0a544d844d58ba226ca269c69709fd128e39e85d289431e544bf40a59366154c230406985a2071c052806887831eb41e04487956a26ca234c01d003206ca222c023003e06ca206c47f129215cc4d88a27161505f61d4840d02f910c63568536883f182c23f892d08c5106e25e89af054a2764153440d808226ea017c02f13550ffe297891a87fb0d7c075423393660b341194303802e0044260848d06050f96254897d08c50f3643889130b010aae42e82aa84ab26b4158825487831ad42bb435193661a744b184d481fb03f41a880ee849b093456d43b99aca2a1a1d1c23513ad0d961b289a887270314279431f864e0c7a1c8c4f115910d96252869486b303dc36e42eb891a2872174c73303e61612159c63b0557244c47840599356186c49881c70201013e02b804f0611014602c805106110a6655b8b00852f1a642ff429393620bac174428d983a30dc4294101935607cc080427393521cb4492426f8a6a20ec2c44269936220ec3c88b230f8a173a029c24700a50936223887917c22e1c60f87b7053226a2003c7f117261fe4003424b92c614ec37f41fb87ee273a048c091053d017e032805f040101b603683a283a7134c57341b786b2121c25041938556064a0d0c55711a9067e2958a36832708e41534191950e2d2c6b14133824e04cc251418d879a10e20c5c54705ae1dd44b587de830f12144de4137890a04da049cc1d10622b6a03fc0f700fd02260448093053d05ce1af89c8827f150c6f341118e4615c438b40db988e1112066c87311d5030e45a8a57116102c631b83fc800b244c00289a90d2e13fa017c56707250016002802f083626ba022c60b126100be4d68045135226ac01785b30f3629b400281530802063429c853501621e3455b88170b721a642ff812d145a030c0be40b1935600140a980cd005e12a425280450802129c4d485b30f3602c40c68539167a18144cf8bc717421efc5c38c29071e028c6118c3510a6))))) (q (q (q (ReplayFast.packedGroup 6 0x844309471f87361aaa377cbd9167a2f1c2c081a8834b192c0d2893087bb183c2ac83dc87770edc1dd83a88d1f37c434741a996ca272c0d444b385c20c22064cb53167a25bc25d8d4d1a7212cc37780c8889717ec2254717898e03220d4cb3d16ca262c31b81a9029e19ca371c6730c6d1b6620a871e867b1b644d9886d135e1b8c19e834913611b8e36c897d13650cf64a4869d12c60cf2243c9b30f4a25f4436848681af035c249409792f2025a36cc4d31279062e4248791031513d647f84f48d1f2b3c34745918e92212c2c846cf84c62bd219acb95066a1aba2d6c5a70b5a1bf2354cdf910b5017623b805c8d1f1aa41e9868e812f20e43978a9a812311fc59140898112025c04882008d670dc4249468f86e21162318c90b0a92145c6e9452d9b8e14b224ccd63093115e64108dee8a932954481452d94aa378228acd531ad114466a888d8897735446b444ad8db22282005c00b1141126e36c889e88f338b443340d79c5a035a21fce2f10cd0f4e717887486e338bc06b4259904e096441443318d1e10bc1c78be10b020f4c60e8b2b17162bfc2ee8d511ace2abc52a8ddf18622bd46738cfd0d6e34e46a68d63150e371c6ed8df30d521d64005889f0a5a1bcc2ab88d50572242c37183310a92398a198c87709360cc46fc84ad14cd0cc61988add16062c844ff89d313b60dc44c484bb0e8e1eec6fd843f1c321454706443f8af23892198c3311c6211e471f4331965a392421f8e5f0a22394a058c0b105c9003600683308aa3003436744718ade1c5a1f0c7e107c107060e089b281e71a74079440d858211c21bac73f1365070e16781c2822f0dd43184115822e04521fdc9470819008601089ae831b0fec0c6426389c21aca122c263048904ee0ab8550825f04ec09741b5836a26ba270c44709c11de62ab88d68ee307bc1a7476f810e0e92077c081020a03ba125c93b04951d9e04083048a3726cc160851a857b0d5413282bc8ec3165448e475b92261afa2acc63f0a4e1562092c38902491c4e43788ea8ddf2da45b384c70bb62d7a2acc61f1495008611c8020896733a437742b5987e156461e401b8032006c15a4349935a00dc1a4823509661c3e50d8b2e86c707e431a4287850e1c4a177c3631a710b8e5f0870e83fb07f4171419b936226b422a85d30335095612a82ee8133026423744b98d6e12e2386caab036103ce4a380f284ab26b420089b108ee08d412a82e70e1906d636b81b48e37339c38d474d96d60a1a39fc48906ee1e82075c081020a03aa38dc7070e3504ce09984d0800b08c4002473d87062512391ca2d0ec111564d8823508ee0bba197cab3065e095219ec799127d0b16162833d0bc506d62ee89e108a906be5f58bed035e06d40d9432f8f1e0894197882888e3120423884648d17128c60a828c8c27012c345411986f60462182c30514420c2a037c06f00620bb2236c2c106f611b430947159356129c38a43c5825a0f12351cce90d450a8e26082a288c31e743cc84608b2325ec4888aca835318dc5b28a83068906360d4818c8063164401880f080a7122402942b5856a26ba38fc44706262f1a385cbd90e151c6e22a8cf519f91c6604580288e2f1e3447442339366123411942a9807e0aa21b2c1bf06c91836252837b07dd17463c6860d156d163e09685ef08ee0f0a081c5450206163a13dc8ad0ba209ea223c447170e0f4c50185808e2b26ac059820b03c11c4e4d4873915e91c3e5c3899e8d17012433444e38912091c1d843e18fca187c34543a580920f82139c9a90a6a255413942618462098217cc3a914220e92179c2f305f2138a386cb0f00da284a072c0e5170e0f4c50185de8e1715945f083d306262f1c2ef430391360c0a2c6c6d90dba227c251858c88ab346422a44b99a3212e2013ca85004d1c1e5428d028de7281401346e798922b6a217c42f18411b962178c22801710bc00540a38146308236ec0a318451b66051800a8d671c343e046378e1a1fb2270c70d183d111e22387be882b111c43c40e581ca1efa202c9e3080907064be81c0838700540e1411984ce105208ac1150231134627084d08c432604310450f8f4a143a2bbc7990c6d039e3d280e686cb0d9458b41eb83d626aa2a9c7770aed104620889aa807304b401c440f84c6103a2a8c3830aa104de53581368a6712342a9412f8d6604ba1a3ca0d1365082629f8532809b0d1c026416184720822099c161026515660a485588c57217c1a84303913e0c0a2c6cb8b0b0d0c0e18185868acb039443c42bf857e134c4d444a398521ce436e42bf857e0e3c0518c5509ce002c44f8c1318410afe15f84d313510afe25188790146002c62a84e7113e304c6104245857e0912251c5650b1a03945a98983178e18ac25189a88b1b163462a86d909cd15965e389a90c4a15944d9897d03811b6600586d9113d15960728b530a0a1e342b246d998263082365c5b911d51a864368926834f277c0d381a91729070e43d81c28d231ca43ae40c98f7203221f3c9a90e5a14d4497898f0d95063e0c783e68ccf2a0c26387150ce5084e024821280ff0284103807e8cc31e144d945338a661c143f3856086cb0d94538455594a62a9c4d94419816a15c40f043638aaa33d43ff416386c610640b1465f90861a8231bc97d0059185613381650829182644e86d88acf) (q (ReplayFast.packedGroup 6 0x2682119cb3d178e111c39c8c5515ea304c49b41eb8df223b20c5c743123e2bac30582d881c316444d8883b0ad2027c3a18605122614d442e8955056e038430b8253073625e4311867d0c8609bc34882f0830b14b4318843f08b204fe1b884e909fe145c6e9899881c3027c4d8853510ba25541f382750c4e29e4129818509d5001e4d889ab046612a425385691076001c32e80e10f361e5c54a40e1936220ec2b48a8b136214d451b85a0800f08cc25489ab094e15a44d889af01a6244c00385fb027e1e6c3cb839b040e022c1af823f01c226ac11984a718aa001c4d8813f0f2e1e6c1cd80d3095226bc2aa848f0bf6123450e82490c5636fc6e9835f086e1e644d68401029205342ae8cf50e82337c59e8415178e111c36e849b09ce23246a28d6f093a127c0df89131a5e1cc439487430b22304c1468b8b15fe177422f82b911ee10fc249837109d22c64557896f1ab60fa45af833507ba0c9c01a81df02a60a7a09fc2331356129c00384a90ad226c441d8913151620a43c6878b0b6216bc1b98995005e0e6c2dc8474800f26b411984a91356129c2b489b1135e1d0467a80d3091a351466f8d6f093a127c4898c5503d61e642aa879b0f2e0e6c103808b06be08fc2478437143a18146e982490c5636fc070839b167a10545e384470dba126c27388c9136220ec2b489131a5e1cc43a185910c86062c09f86550aba001c29d418b8c1e062a0f5c233095226ac2538569136220ec4d780d3037e244c54588290f1a1e2c11f85a10b6216bc302826f0e660dcc017899507362b0418d811103d5038613785c70b42167c070861306361b3a321c5c10a06159c0d186748c57244c42e82ab110622c22fac65914721d7a119c48d135606fc4d88535135a15a42fa8233107627c42008555059e0b442e78a7b01be097c58885a100b617fa119c5f5046626aa308c8190f36207453c45f58aee26c22bcc377098915962fd88b68a6f18ec24a4501969214dc1de850087a712e45a48537077a0f4a162c9510589155e25b8166824b29ec0924551933215e229bc55f0ef1144624489f106ea182c2124501857223dc280450d95fe17744b7847b11ee10fc22c837109d22c6425a8d4d13062d2462a8b708317304c0d0828d05722e2c47b8aff087e17740c543d385722abc1e9418b92de062a0b3c167121610fc24983710c2213a20c5caaf0316124a1e9cb190a920f4c27486b28a0310fc557845903172c640a7c4e906e1051e0a3814e8297052c0aa818a85c71c2c2b282e289ff37cc35443d39be20f4a274cdf10d5113866748706887f37e421f44799bf211e2068c0d10a21117e2ab8510881b034446a438989c22caa18bc6b71a75032606489ac85bb117c4d741a58c86069202ec05d1365045624f8114858b25e4280429f89d226aa0fdc4a503f5091e34489a8847b0b4427f41bb8ae218aa018c73b0e21003e25382c4801b003c006401d8026154200cc01d003200c2004c97b001104f60dd813c812f240404b41c3881a26ca008c011038506b621a84010e7a0b7a08ac20f0229041e4d78435045208f42718a5106be091c53d82df062e0c4418a8125097a0bb40d6803f006a018414f81070e95002648b8008814b0b04052850d071221ec2a882dd09fd140641f88fd0f050b2611a847708021cf421a82c889d307bc5c643e7936225542fa43d7895212941eb439d89d214041ce438593521cb441d85350f3a1e5c3cd84610a6e182c1f3434d93621e4424484d1098213fc23287e9069907ee1c281fa856f26c44aa8797056d1e16271843509a1092e6098b3d178e111c60e824b135117b641d89a90a6a298c13780c50bd90f9e53183e70bce10823c0c43516f11dce0d1877289df1cb4277411793fa045a391c4210cb90a0614087888553091c5be84bd05520bb232ec4ed125d07ee13381fa89df19ec277865c884730a439c84228d1314bc4fd45bf8d121c8a29dc53b0b7d1dee1858249164d010e30289670e8a072a01dc04300750e4613a83908e2f35142af896e880b0844101834f08091a3e58c868e8d2714d4349446996a611a438b424b967a092a367ca8f01e90a1e4d98799129221b43c0424b8d9e092c143476f89c230c20ffc91312c61d6c302897103fe2cfa315c9ab016a2b92314c9b3128e18aa0a7c14f03ff1a740ff45bf8a5e16fc49c4345936218a41a247699226107227fc489010e13fa3acc53305351c2643d80a48e0b22144458a62882310444d546f98b5214ca367c2870ed21c245e386ce8dcf14fc38286f886731a744b18339137118564c387d70fa60d32283c39b167d1046547820b12610e7e6a2855f073d0fd60ad83f5017618321a2c8010f0d092e5b48b67150617541a241ff8c0a1d0c12540b783fe02dc4de43d793561cec20843d58a52141a1dec55f07790df611883d48227188c4658112845708ac1be860087ab0f5c10041138226188a1e5c9dd07aa0f3c5cb40b987960bb201dc03b0c6901f60c682ec808f054c1328047017201f2084cde71bd219542a283d5020e042215ac4a50c2903960728c1d167a30c457a86e7056a1b8a073c23901cd1d262688747841602ac3b7461586f618521fec0a3093503b63a380ed05d9042e01f810b07f9151e10885468e8f041455e4417807e0ac420b42c581660b1239fc74b0871042608489bc8e5f) (ReplayFast.packedGroup 6 0xf6c192884104a633d41d981930022374c09286e10de21ad444386cc824b30a43458b8b15fe17740924155935a26ac4d78435008e26cc0aa81c5038e13420aac913056e26c40c5879b073607b440589ad0556011c3ce8275084218144d589af086a055411942839172120a092cb3d082a111c36e849b19be139c67a88c908be304c29180e50ce6268431b8b49162635340b784bb100a2abc1dc855680230d7c24480110f020494154423393e2220c36841559366138c0aa418b856e09d421089b112aa26ac02389b3135e26b421a8535031607140e384d0831726c441d82530c2e17b439988a30c76062a106c23f162107964d889550a6a2c8c3f0879110ba244c16280c51576159433641c9824229e20cecd4d155e0666544813e831326b459e8c130c6e2da454184c70ce615fc1958b3914c60bb41bb83c4827f14b4318843f027e124a0c2c2bb029d055643d84d482a7337c0d3850c829b2a24089cdbf0309035e5a98d2f13622d246a684bb08f623dc21f845906e213a458c84b50da61cd45af88050366131c211409f8b6614dc062405393660874593829a808f15dc4d840079362001c4d9894910da0d42010c61301e9003623c84e901ad001e48989b10c0a001c312872d028a15a441d83730b22025c1378693156e19742dc836705ca23c43b186490c46044c2db4007800e15ac6a287430c0a244c69789b118aa26ac59e8415135a2f1c22386dd0b1a1a2c5c5800d0f32011c25484a71ade337c2b4883b06e61e5c379839b135e33d432181ed0e822bfc6df85dd08be0ae407080210a0a16e41b389950636247c2ae814907ba183a010c9ad08020dcc1cd85690e86181448986690cea06740a9820d0b8a170c0104047801a001c3a189b11356011c02987970736027c28285b902f20d9a0a4c9ad1a8a26ac4b78aaf0a9210fc249837109d22c646e9878481c323c4477878d0b71027e1cd89ad080216442b487430c0a244c29a86ad0cd219d40ce81530d0208342e28021100223c401984710b71014e34d83ae808f26c4006879d0f32315459e8bc7088e001c20a86dd0d162e2c2c6856b1a8a1d0c3028c29122634bc4d589ad0ad220ec1b987970736190c30780470a0a16e431389af19ea0c743088dbf0e8208cc0da81a11ade25bc15c8aaf030a2a246a68b4919be2682023c9ad08020dcc1cd85690e86181448985350cd219d40ce8153041a17142e189af004223c42dc82fd06e900862c8853504ee200401981f908e20a2c4ca870106d500360038913136226ac04f80e1001a12a42538abf109621140cc85691076014c414878b0735003600380e10e0605540a681490ad61d0c3028913136214d44d589ad0ad220ec2c88401050626b44d58007013e038420089b1107615a419c87430a6a0724010863b07360004023804b0b2609bc2ff81291502003421e8494808f001c2b58d451a5e2cf420a8c55178e111c2c686dd0d162e2c18e8cf51852038419c89af013e00841cd82b7046606d422f8dbf000218cc55b863b13561d0c0e48591136220ec2b487390c0a244c4d68047135a100441d85690a6a16542d2826f0bfe07e439981290c6a2a04225818903c9011e41989790596011c21e8714859726b44d7874119ea262c5e3891318aa2cf45ec866b0b0215644b78c1308f62d945898b5b1692353425a8185093205bc40242838b9e21140cc80530c7218cc31d802f12f20a0c2ca81130d3e1bf44ae861f0cd6187409686b90d7a213c349878717121ff427c81d2850726b4200883b0a6a09bc2ff820d0e5204b434285c90c39083641d826f0ace1ccc1b14199908a15a438187430c0a169c2cc85ad0d3e09bc35c895d0e621ca430f89bf118a1872029c9ad08021c0c3a186050a6a19a433a86ad033a054c1068681100200cc32281f90e62169430f895d0d3d00864d580070e8615ac0708339013e07244d68401167a105462a8bc7088e163436e868b17160c7467a8591136220ec2b4870302aa05340a48d450c0a30a448985351a5e062c11981b508be008428285b911e20f744bc85930af609bc0fc873303a613ec484840705960b4c46286830d921a5c30e4021936214d441d809f031636fc4d78355059a26b4200874119ea16442b48149029a15741958b3d178e111c6a287430e72181448986690cea1ab40ce81530042011c1068219182624dc1ba88f103460a0c2ac8053136220ec29a8d2f03f2337c31a850d0e66374c288826e80a7159c1748921033225741768053116507260e4875887bb068c47585e5156d0dd64d6840110e616e42078471087a118c01941a3852e2c120c5c88d055505e62f2829681c3001c04f87430c0a244c4d885351356038425484a7157e15a441d88290f1a1e2c55b85b90736265414b8643123e0bc412986c50d861d8413740e1800e027c62a8b3d178e111c20a86dd0d162e2c2c6856b1a8a1d0c3028c291a5e26c44d589ad0aee26bc67a831d0e8203846df818b135a10044d8883b0ad2244c29a85c10a06031432185670e6618ec1cd81f9034605e4000866b0312060c0f2825e8317183c0d08233036a25bc23d83dd1362183c0708dbf135a26bc3a08cf50aee20ec2b58d450a6a34bc166818b05e21574129847f06ea374c47b843f08b20dc42748b19096a35345a48cdf13410f766b78aaf030a2a246a68b4919be))) (q (ReplayFast.packedGroup 6 0x14d46978c5510521e343c58cdf19ea139c464801f08fe032406a878b0f1a127424f84a9135a10044d88207040607740ed81d10416035c23f835f135a10044d8883b086a14d418083db09a22a4c046813b02521cf4598806300820be42ff817f046209f40a080cf00de050c04a810500f2195c03980d90135035e55b85b907360a5c53f86c500721a4a06ac0d708fe03243c5878d132a18141af89b11076244c29a823f01aa2adc2dc839b06360a5c0bc81110d8a2ba44cb8213018a16242ea804b0c260bc433786ed0cc5035e614868b17162bfc2ee845f057204946df89ab1366129c6b78d2f167a10545e384470dba126c62a84e7135a1d04464845f057212a439c835f080226c441d843516a614d418083db09a22a4c0468157027604a439e82f90bfe08c4032810b02aa0bb44b78a83155e1dbc06b4125956e16e41cd831b052e05e426886c50156021c06280290c1e0a240a4401f895220a43c589b1151626b420085350f0e0c9442082530be6096c1d9832f0ed604942488641003e04ac0b6874f0402259c1e383d90dfd035e09f8af516ad035611f808b019218144d68435013e0d7c20089b1107614d4180852507b6134454981ad14f61bac378812902720be411b85ff0f3e042c0ca8b89031609ea064c9ad08021e1409d81290775027e0e281c709a100ae30289ab1362001c02389b3135e20ec4d68435122614d4015879d0f361e5c4f8839b12da122424680c7013e11fc4c38aad07060e045498b2708222a3c11381c91571027e62a8b3d178e111c20a86dd008e26cc00889b100561e744f8848d0d162e2c2c68c29090a1ce46a289ad080236fc4d589af107610d43a085351a5e33d418e809f18aa2cf45e38447082a1b7402389b3002226c4015879d13e212343458b8b185212246e9896d0f361e5c1cd87390c0a35144d7800706be36fc4d5883b135a1d045a989130a6a34bc108820b13d616cc55c861317b22b04046858101e2014c2dc815f1826092c2c586ef036a06f40828b1308be0aec5ad80d6813f24c411380b309a22a4c6b78157130e304c4518473126e0ba457a81f919be06d401989a108be069c04f40c7903615bc40b86ca813f2d2415c896f1a9a0532029cb3f083a06f44ca815f0b1500ae39c86051a8a26bc003835f002226ac4d88047136620ec4d684350e822cf420a8bc7088e1b74489853518aa04f42c6868b1716064c015847f12a6261c439838307022a4c20884c1151e0c04043822713e20844101820f12da120459385331166092418281c90ade33d418e809f04920d7c4d88535135a09942f1881500a628241df879f055e09e4152804b0c11027e6b7809f130e21cc48989f112da1afc5ec8b3d088e105436e868b171630a43028dbf16a634bc4d885310646035420d824d017a304c0da8b5b05ba117c0648b491022201415c8aaf0395027e3cf821d03bd00ae4d58007008e26cc4d780110326244c09e8c290e7218146a289b1107626b421a874116a614d43c383251082094c01580b50ada15bc49885b90422082c0298d6f013e2f1c59e8bd90b0202d467a8dd3135a10046df89b3136214d46978c5513560b3c16884c114f60c6c09d8129092a304c125842100be1bbc10e8b1319be22c459c8b5b02de0df433980031692204457e80c706622a242a8409f93e225b459381cd043a141a015cb3d082a31545e384471226001c02389af002204f42c686dd0d162e2c18e8cf5136226ac4d9883b108200ac29a8253064a1e1c0c98dd318521ce46a289ad080236fc21a874116a634bc0dd809f136214d40038047135e26ac4d9883b0022244c09e81930f0e094c420802b03762cf420a8c55178e111c2c686dd0d162e2c18e8cf5064a374c61487391a8a26b42008dbf086a1d045a98d2f059e0b442608a7b027604a44518c1300be17fc39982e9126e039409280c503f206d44bc897b097e00cc66f845f030626842868bd912ee035a04fc9f112da12140a989b10a6a1e1c2e7825b04a621041928605042227ac04f8ab9039a24ec17886fb06561a6c092854b12f6153a0a9c22709a2055c09d81290e7a304c451805f0bfe11cc49b80e50e660ba409281d9036a03140fc845f0aba054c01941df873626543b441cb8772044a0e4c605122622cc35f8211013e072c35d8589037a2cfc2a582f10c72153410c850b04821822029c8251046014c53c41bb8c0a0d7c4d98913135626b413280b3059a0a6c16c80310bc624c42428481039a0cfc101820b013e27b417882a70542092402581fd0cd50536557814c832726b420089b1107612242bc878506ee210409d8129076e0e9a09ec35f135a10044d589b1136620ec29a8207091a022c0dd820d02ae04f41c181291146261c2eb84c50bfe1ccc11b878704a6042c0ec80c5084a0e9c1788b890dd20d040c5c249060905566ad8d5907d21df41938029006a077a092c2530f0e0d7c4d68401136220a4545832f0e561e3c12d842903261dac17684af0c820c8419487fd051e1d3a008c2b704ea108430289b112aa217441d89130a6a00444b5800916461f843f287cf116e0a0c0f24011935e001c1af82b704ea108439c86051362255442e89ab008e26cc41d89ad0e822cf420a8bc7088e1b745a985351a5e31546a281550952129c5038927039235bc66f8627132a0d9c522878f0602) (q (ReplayFast.packedGroup 6 0x111c36e89130a6a34bc62a8605005612a4253849f093a35bc001879d0f361e5c1cd80c701c2007c019847f0f5e03246ad80390f361e5c1cd89b30f3a0d7c4d6840110760c6c0ab8383027604a439e836708ca0be42ff8231091a019400281d501de0bb401f8a2f06a500e626880150e8e02ac043806713f203a401480550212012c309866f008216343458b8b00ad00ce00f89131362000c3cd8047136626b44d589af000e10d4008809f005612a43cb839b01c2031c3ce84a71ade127424f860506be10046df883b167a10545e384470dba34bc62a8051003e244c00189b10f361e5c1cd80c7008e26cc3ce89ab135a26bc00384350022027c01584a71ade127424f84a90e7235141af84011b7e20ec3a08b3d082a2f1c22386dd16a614d46978c550636055c09d812906ce17fc019838302ae26b421a809f06be12340458127011e042c07682ed03aa03ac01c8b30806730a42c6868b171600141748c1303f2337c49b80330de62bd40c181a703421c6c37782b912de2c4c55786a3007501462688785002a1d1c055808700ce27e4074802900aa042402586130cde1d1413b80410b1a1a2c5c5805100ad01c625384a9152e01dc545406386ee0d32030c9b30c0a25ac55c86150fba21cc1bb821680af35144d687411366337c67a831d15fe06842ee82b90291014629a863f0a4e2d7c24180c4809f12a4200812d0256068c1768873047208c436f8a31060901061af848d05d61bb4047824905da0f7c09581ab08e2178201dc191027d00160948383135a10045988471009603ac2e58005011100e60258470803f26c4001879b0f2e0e6c4d58047136626b44d78007086a004404f802b094e35bc24e849f09521ce43028d4506be36fc59e8415178e111c36e8b53122634bc62a8211040e080c0ee81db03a2082c2d98613185216343458bd91716160467a831d003e35144d684011b7e1d044d98bc718aa26ac59e813b0252018c020851d0cce1df43b781a115ea0ae40da896f155e04fc5448d4d1692337c4d0401f89a21e140438dd301e200ec0818b5f03420ae447b843f09260dc42748b19155e25bc12581b4800726ac02389b3135a26bc00384350022027c01584a71ade127424f84a90e7218141af8dbf136220ec3a08b3d082a2f1c22386dd16a6244c29a8c55003e02d42b6856f0b72000c23f8953129e032402889ab000e011c4d989af0022000c23f80c91362253c4a9801f0ade15b42dc80b5135a10d404f802b094e35bc24e849f09520d7c2008dbf10761d0459e8415178e111c36e8b530a6a3154103820303b607441058c290b1a1a2c5ec8b8b007215bc2b685b9135a100418d8383027604a439e8421156e0be4031804102fe08dc11880cf09620bb404a82490ecd00e626084d1010e019c01c804f0492154c10e8305089212043cf8057064627b40be812b05da0c7c01a803f0076018201cc20b040e08442b7856d0b7202d43028913135a10841cd8995052e29fc2d986130ce21b1401c804301e209dc135405180a215bc2b685b9016a26ac4d984a71ade12a46a289ad080236fc59e8415178e111c36e8b531a5e26c462a831b070604ec094873d08422adc17c823704621d8c032879f09622bf420d8c13049233d422d8389060623241258b8b036a117c15c8071091a1c64186407198522d945898b5b1692353425d8aaf027e2a246ac82f302a9014626084d10e8e021c03380ad17b203a401480550096017c3c588eb0c760a7c609807106060a3403a8b8b023a01cc4d689ab086a027c200848d0aa612c411b805080e730a40278249043a0c143cf80c11712176c08d405f8ade15b42dc8605122610841cd8ac1052e29fc33787450d8a09dc3b985cd080e160c48484fb03a5013e4d8878b0ec635144d98d2f167a2c9c2588309011e1ecc66f81af0836356c379824d017a068438d809a8007007c2b7856d0b7202d44d58047136626b44d78007086a004404f802b094e35bc24e849f09521ce43028d4506be10044d8883b0e822cf420a8bc7088e1b745a989130a6a34bc62a8787064a210412983b300de000c4d8883b108201bc1d983250a6a1e1c2b7856d0b7202d424e849f0c0a26b421a809f06be10044898203009e07440ed849d093e26b4200831b027604a439e842100be0804020817f0876110410e831f11620c2404089dc809f1304268808700ce01cc10e8b2711620c2402787fb064e2e4c1ae89ed0872063418f400380a230a42c6868b171601f42b7856d0b7202d44d684011b7e26cc4898c5513560c6c0ab813b0842114c02f8c13043a1ccc072818919be2ce40138b130e36000c0d0809a80fb1304268808700ce02b4074802900aa035410f821d11d62c9c31d83b10612023c14f829100f903564d8853504a621042b7856d0b72244c210839b052e17cc096876b040212444ee816d018501f603e8b9281371a8c4b782b91692067203ccd4d0331014605a835f135612340458ae90e32014405a89ab0636055c0948421053e080410e83cb1161014626082eb011e014412482ed045a22c2039c207042226c429a82530ade15b42dc860508420e6c4ca81790b6606e4178406f935a10043c28379076e04ea00fc9ab008e26cc4d689af000e10d4008809f0056129c6b784a90c0a35141af8dbf136220ec3a08b3d082a2f1c22386dd0936) (ReplayFast.packedGroup 6 0xc040d6407580e216e418081ac80e7244c0008049135e01044d989ad135611dc0068235028a296c55b8301035a13d40244041800226b411a897d008101c63968569075a13b42cd807280d726ac11381ac80cf0b042b489ad0a761c8418c8057844a1152024c001135626b4024897d130a26cc16080570416089c4d7843500cb027c02e4057935625f44d9898508ee021416089ad08fa1bdc20082350ad2244c3028743135e0d7c21a8067013e01744f880ab14ba021c03d822712da12142408533164e0db41018aeb0eb622cc4f685970b52092459f835d0cd62b0c185863b0bd210e416d849500f101264d68401009201c2001cd3113660d7c3a08401046a1e3c55b88191566337c18d8d6f15fe0ae42ee8717155e000c6f38de90a8a0f64040865b0a1e01ac3324049935a26ac4d7843506be01dc2008001046a15a41608477001a027c39e81ad151e2974043836d00ae082c02485f101ea1ccc2e381770b12139450d8225165d015e4d68077000208d44d78477135600340d68301122618143a1842b00020b0423b89ad135601d44d7800f00ae1d0c302891310da258c0ff80651165015e03e87431226315459e8415178e111c36e89ab000226b403b8235135e11dc00681ad18260a345c58303086a027c200873d151e0b0403d808714ba0c040078d6f00ea36fc2af878f0f1a1e2c55985b90736136c2a281ff0b52015c2998d3105c20c1a03ec7430c0a244c62a8b3d082a2f1c22386dd00ee08d400681ad18260a345c5874119ea0c0c4648435013e29741b684010e7a2a3c03d8087060235bc0268dbf0b2215a42af8d4511d623d44938a790c7618cc017829f1a62068415c807d108a16842d785ab0cd614cc13b855308ce0c1c55488b1093e0c5418882db12ba0d3c4f6819709060f3c03c843880fb35bc4d687410ad2157c415822519be174c57f85450bba052203cc4e504fd01de0008629058221744d589ad1226181403189270dee26bc1af843500ee0854472888301861ad4124896d16fe10b203bc74305820c042a08533085901d624489af009a0b042d18115020d01ce386856680e326cc4b1869d10da25f438e87ab06a20f042b489ad12261a840a3839b034629e41cb812d0d8a1b1c40383fb018a1afc178403f800226b411a84f508ee100439e8913028a1cb44c2858514b6194c3c78ab7135a0c041ea803f09a1019e3a18477058226b45568387013e14cc17e81d680cb25f435083c10d3a1d0c48989ad080216442b4863b0c660e6c2788ab709ba20a412c89c704da20fc0d88941124226fc380836d090613942df875080c725f435083908077177406882b916920f4c1de8d4d05762abc4bb803a80bf34c42804041823e100c4368913023e1a8452d890111f6010202ac459130a124a028cdbf0abe35141cf8078808315a43c5878f0e5a137c27886a7156e14a40bb85c50b860102023c87310da26cc0df8b14808316d416a8430807f0894483403d92fa21b43d587ad103229e201dca890057059c01540399ade059c5448d4d02de0c5a019c6a305dd00ae6df813e801b0e04167840e800f0adc3aa40039632152400640019362244c0018625000e121c00084a9028a0b1c55b87130029004604583a50c060faa000c0071362121c00189ab135a00441638015000226bc21e84348023001c4d88791000613d4243872d028a0b1c55b801510de14243bb896b0a6a26b42008a330d4a08dc1e48011024500560a2883b0842197454a40078006189448989b1000e26cc436813706fd001e0018913136220ec01584a9028a00cc4d5802b094e12a40018007136220ec3968625122614d4180856d0f360f6c0cf8121018a2a2c046878f06c226bc01c80150c1e2d7c2fc82110215005601584a9136226ac25380030d3620ec39685350ada031400f879b135e33d4290855d08fe337c6b7801509ea34bc59e841517b20c4c6098dbf1a8a26b43a08c55167a1054372849b09ce23240d082b913560a345c58aff0bba25bc5578549087e124c1b884e91632374c0644033956e00cc52d4039935e26b4105804912e600f458480eb015e04cc176403390de1c8c2dc402b935a26ac01589af013e10d200dc9a112de2abc0898b19151218c46a6843f1692116400d8371051213a2015c0030c4a244c015847f002a261c43988f10c0a0e041c189ab151e10440d2402b936214d4001872d14c6244c312801f1076194432788f1010624ba00fc9b1107614d43cd878704a61cb429a869b003e17ac38186d4803f20ec2b68393033d00562bb89b0802311fc2bc8377076a0eaa002c53f001226c43c889130f3e1f8c3f087cd0d9218e431985b9156e1e8a001c9ad002210044d589b1000e011c4d989af107610d4489853506be027c0018791000a12a4253801513621e444d68401136620ec21a89130a6a18144b582c715720d2c3e987db0fba11fc3cf8a97046e1e343c5873d00c60f7a00ac01513621e4429a831b070604a403887cb02f62c8a00ac4d100c6005418087470156021c4fc80e90096007c3c887d10f961f3c1e68070803f2c8c4a9894f0c0a0024284839b1582017c070866f0e6e197c13b8344800b26c43c889b30a6a26ac0308931044e02d40598a930b9e261c3e58090800726b44d58047136626bc00384350022027c1af84011b7e26c459e8415178e)))) (q (q (ReplayFast.packedGroup 6 0x9d415b84211362255429a883b11722174000815b07ae02ec16182370f360d9c323839b0bda0e743948731050a246c021875c800f0fbc1c5838d089e18645478301008e001a024c9ab135a10d41af804d0002056c242848104ce0fdc12283ef081210f445181ef030e0cb41a78ac306860ccc06e80e303c101064d484d3000226a41eb89af06f601244d5800106f626b44d7800d13520f5c4d8883b086a10f42308040809326ac4d6843505820e1c026800102b6099c1fb824507de1024330843d082617dc45187710f61011e4d588a303c20ba4108815f158100ce55780330d1d010600084a5135a099c1bd83f5098a210201fc2e30dc9000600089a8807720ec3c885ce8073244c38f403584660aca001caaf0005000626980008057063c3b9866e805321744d889551686133200cc6791076089412a4003896e00aa000c003090e000416082c7135626b401c8003001218144898487058e00044d589ad10ba03cc13a8215135e003c00c898512f200a410b85090e4a1f54210839b117222ec2ec865f055614f43808483006900e623b803910e621c4436886f0b7211ac55b842105fa0bec4d7800f013e0f9433c883b00ad00e600089ad046a000c243847708021cf4160860512260b1c4b589ab007200044d682350006121c23b84010e7a0b044d58577135e0d7c0068435035a17dc21e808714ba00ec23b82c108ae1134036830f05b6066a01dc411135a26ac21a800d087a1a74200873d0c0a244c4b5806b05462c44108850913820da201cc6f7042e142439287d90faa1f741cd89af1572003421a81ad044e10f4547807b130a2a5c0d1878f025a2acc2ba4035910221f439b87510c8a1a1c1ff4029886a168c1148709014a004c547401990ba25ac4938a790c7a02c43bb887f0d49000e0018019136607044be86a08033304c4d58041135e00a442e89ad000221cc122823508ee00d40238c290e72315404989ad135e00040148873048a217423b82351356010400c8747035900d64d68b3d0db21d1c0d6401998aa26ac000802910ba011c59e84150146128c5c58739185212b424b802710e621b423584850dee374c23b89ad046a000c0a2886f084236fc4d782450386003c6b7874105821cb40208b531a8a01342008435035a11bc036857d013e33d418080ab00f612f400c817107ca1b5c00a85b901ee2cbc66f8d3109da2c4c11286a3039e00ea014c0291226000c31288f10c0a26b44d7800d000211dc11a8041135610d40d6803f013e02ac3a381a4805313d400140199506131c05c8426800701045a987390002315459e8bc7088e00644d9886d12fa1a744b18b350e3a26bc1af8c1300062bd413189371852123c073875b0835000e00c89b3000215dc6988b3d082a2f1c22386dd0abe351462a8303051a2e2c01381a1135a26ac4d78435003226cc4b1897d10da1a7438e87ad0f560004314875708022cd41a88dbf0aee29e41cd8cf50ba2000c09683fb1ba500660208739000231544d58049135e006457a8c13135a10d41af82c1167a2f1c2238b5304c624dc2638c29091a2d8c222874d0b022f643a3842c803301244d78cf5135a26ac21a809f000211dc0068401046a304c1af82c100821ce448980190c0a351462a8b3d082a2f1c22386dd18260c0c1468b8b004e26b44d787410002157c0248cf50dae10344d586f71ba610d404f8477001e35bc1af82c100822d4c39c885d0052261466f89a109721c5c55784b7005600e45448b131a9a2d24698806312da12343ad86b5185222fc371402990ba18144d586f7135a10d4032805d08ce08cc4f58a5d12da0acc1b686b5092a1c1200cc73d035a2a3c180808700f60144439886f155a2c3c2be839b009e00d4014801903b6074431a4051935a26ac21a8235080211dc39e874917b2027c0068a8f058206b403d8a5d010e36fc37b8dd3001e35bc1af8741178e2d4c62a8b3d00be26140288d3100c60b843bd40519a8a105422386dd06060a345c580270abe1b5c2068dbf0572177438b8aaf00a22c645a4863116b610fc234806680bf315459e8415178e111c36e828d17161b5c4d586f71ba626b421a809f08ee0c0c013800f1ade0d7c3a0804d0582019404284670406083c6148b270dde09245898ac3060a2d6c32a82e10972017a033c0550a8a053a031c42d010e12cc52e4049935a00044d5804d058221b434e8963135e0d7c11a8401001a11dc03181ad00de244c30285f711660ec4228844d090a2c3c11383cf08090106489800100921cb44d78041136605144d689ab001e01cc53582c108ee01c403b80671a622cf420a8739130a021461484ad1ade1bdc6e9800d19ea08d43a0855f1a8a315403a8dbf00fa337c11284e705ce232415d807880fb01d46df800100921cb44d78041136605144d689ab001e01cc53582c108ee01c403b80671a622cf420a8739130a021461484ad1ade1bdc6e9800d19ea08d43a085690abe351462a86050e8618943218cdf0aba139c464807880cb26cc16089ab086a089c032407983420ae447b843f00aa0dc42748b19155e1c5c2ee8aff1716128c36e86d9041601aa03bc569107609bc1b385a1105d01d627a804880e726b44d789ab0002012402089b308ee0034160823500e6217403a89ab000201cc42e8049135e01044d989ad08ee003411a8145156e) (q (ReplayFast.packedGroup 6 0x19c402587450ab603ec19a401b936600144d784e3135a003401c400599ea35144d689af0e8200c419e86251a5e26c462a8bd91ba6244c0a284f51b7e00140128cdf057e26844648b4900061c6c5c584a3005600fa002cc13067a2f646148c55085e128c5c58031067a13d46df8d6f1a8a34bc62a8bd90e72002c2c3831d19ea06d422f82b9135a26bc3028dd306be02843a089b1003600145a48cdf134100ae5a986ab005d000e6a68d2f136235bc22f851505722abc0018b191512242c6ac8d5b12ee10fc3fd818500a900166df89131a9a1454557811316322a244858d591ab610fc3fd8459000a053a00dc6251226181400384f51ba626c404b8d2f1ade1d0c2c889710056337c00d4039814210d412b401b9b7e06d400d4033844e0402018c9af136600c4019815a806326b4006851f0c3600c2019c9af135a26cc19e89130c4a181400683f3094a07cc01b80a7042210cc338804b0cfe09c40c0809f0252110a018c43509ed00a631289130be90096254897d1365007e1ac872f143d006631d8356802b25ac302853f0dce2ae4022400f86e61aac2dc40078e6e1462002c2bb0aba287c1ac867b0422102a000c007000226a400284a5090d001600289a9090e001a002c00508ee26b400089a9135e001c00f8025002a0f0c09682c70a120e6c11a837b07e60eac0078267122618144b584350592135c37385d10052001c4be812f08420062014c54304860f341ef827b08420e72012c001135a26bc0fd401f800a0d94000401584ea244c00380090c0a005442e82c712d6142435a8aa30842189c1cd88b90bb20e7450a893b0a5e14fc37a85610e6e144a00ac731058900160038005090e26a2002c001135a12940028165023226ba002c9b1135e20ec4d6800104ce244c25289a90a6a001c0ad843503f600544d789ad000210d40ad89b11076099c25289a90a6a001c3c88005000e26c40598001094a26b4133835b0f22056c41d8535037e06dc06f877f053212840fa85710eda0dec1fa82ad07e208dc4f68a09016e043427e879e800b25ac30282c707ea009411b8841087a254c4a78031000a1a7a00ac79112d6142426982c700120e6c00f89a9000e14241278014803f0fd40128237108210f43cf829502a2254c4a787e10fc61b241088419126200ec3e2800106f6056c4d683f7094a1a5412f8a8f03d2181c02d87330752031413d4015800e26c401d88470f22197c29a895510ba185c00a82690fca1f1c06282831485005648989b10a6a00a4003c9a9006626b40038629046a00041f989b30d3a258c4d7835f04ce21b44be801515c208ec3da821b0c5900564d68001000e18a41f989b30d3a18144b18033135e0d7c133886d12fa244c2fb88b3068e1d5c00a8417003d00ce4d48007136626c44b1869d050d00ae6ac8d5b0c7e149c35787fb0fea243c3644025800208ac4d6401f846a27740b085fd07410056040850e800f00044d689a9000e134c4d582b5135d001e4d4800107ae26a400389ad04ba00544d7809f135a10d200ac9ad000200cc1f9837b000e26a412e801f091a288424489af001a244c312801508fe107c358862f0ae618844948399040a08440354015935a00041f9837b135e099c31289a914421cb400a858f08ee08d41d18a6306da14d4149865b05ea0bdc15880250549007e4d6800106f6001c4d4825d0c0a1cb423689b1107614d41c284c51082094c4d7826712261894300802b02d605a449d84c115aa27c200ac9a91226181439689b1003e20ec29a802b002a26a439689b10a6a298c2f3883b091225b456289c10ea600e43918994802b21bc00a403993621e5c10e83248067001c4d486050e5a00cc3058247008225b4244885d007101064d4800704e626c40008041128e146a020c9a9000e1cb40198273136217bc12e89ad14c614a44d7804110e621841228974808326a40038273136200cc4d7825d0002146c3058001135a071c4d4872d048e09cc4d8860508ba258c1228117007100ce4d4800704ba0004019896d091201040ae838b071a2a3c4d7835f135a000413388730c0a189448984d315520f8c1f68249053a1cbc0f040418066217400389a9091225b439685ef14c614bc30280398c4a244c47f84ef142900ce0038273136211b400040079352134c4d58041144226bc00089a907ae26b4006837b086a027c00384770092150c55685f6800f00044d483d71356056c003837b135a26bc13383f1008210d404f88a303ea07bc0c38485172a1ccc1af83f70c1a36fc59e84151826028c36c828d07fa1ce42468c29126e036c24b8c5515ea009c48984891ba62884240896d0e822f645e385811a8a26c46978039107614d42bb80bb03422d4c3588237035211fc1ca81511626191c6f387970f3613845c9839b0bba25bc23d88f700860cec6b78cdf0065010e32b810f04de15bc20c89950b7208443b440398e8615a4302800107ae26c441d8535017608dc01c886f0f16088c4e282c3083e0f4437d86c1018900e630287430d3e150401c8ac1073616e40294007935a00044d7826713520f5c4d5891302b601042448485090212344b6860509e61ad41248251000e01341af804907160e341f18a8f044227b41534007935209d44b686050d6a26b4000826707ae26ac489815b07ee26c415b883b0a6a108421a80071352) (ReplayFast.packedGroup 5 0x7c02c89f104222ae42d982ff05f619c430987dd04f61c9c04e826102ea03e42fe4003935a26cc002851f00061e144d74003935a26cc0028c131a8a0cf45a9870b0802147c01b8bc70e7200c462a8dd30c0a006c01289af0e8210d41af84c109a20c040348087000e30a449b800915ea06cc001401b8c0a244c00280a1135a147c4d989af086a0d7c006809f09a2016426c8087003a084430980cb01e1002626082310472023c36f830b08920262003c913014207cc103848d0ac6114c512804b0c7604ac3378b8501c1000e5ec803f0e160c0c1468b8b004e177c6df8d2f16ca2c4c27085dd00062d2467a8b5a800b26cc015849d093e006c4d88005067a00244d780970c4a244c0148033067a1814003896b040e1e4405089ad06be05cc045801115d2184c07f867b0cee0f8407d86eb05ae00e43ba8337005d00ce19e89b1000a00a4489801b001226bc04b8625006500ae4d88005067a00a44d9801b037e00ac1bb82ad040e26bc24581630c0a244c05081e703ee07c44d68625007100ae19e8913003600144d88009135e025c3128509005600ca014c9130c4a1d0c0a5802911da13242cd82d6807301fc4f6820701420d7c045871900222ba407e83c70cfe28641fc873e80670cf4302800712d6081c3c880a106be05cc04580110c2603fc33d867707c21bac16b8775099e00be26587de8057244c31283730d562a5200dc005006226c401580251226006a015c9ad135e004c4d689b3135e003419e8005001202844d880970c4a244c302896b000e10d400a80390066027c00e82110b660db42958a9900c20bc437f88350b75004e4d98377001a10d401c809f0026130a00dc145058e2adc326800b858e20ec210868c800b1ce462a800515ea26bc4d8800b06be26cc00d8a07004a26b40068031067a18940a2802f0055002e4d8873918aa001457a803118520cf40058c13126d00be4898373001e2c12015c20701422ba4065801d0201006e05089b3003630a406f401b80620cf40058c13126d002e30289130c4a1c2c5a9800f0b7a192c4784005806213d44d98005135e08fc10380a10016138c080400b801600946df89af19ea35144d6874100620cf43128d2f136231545ec8dd3028a337c15f89a111922d24001871b1716006c489802b0e15006e3728c130519002e00289b30142037a002c03109ea26cc00d849d004a00144d78115067a2f6439c8c2900160d7c05089ad0e8200c44d8809718aa36fc01780411716128c609842e808333d46a28d2f1ade161c18e81b508be0ae44b78aaf027e2a246a68b4919be2682017c6251ab2356c3fd87f5122618144db80070cde))) (q (q (ReplayFast.packedGroup 4 0x1c06989b0800f00140058003135a147c4d789b3001a001c21a835f05be01a404380090365002e4d8800b01a6000a005c33d17b200145e38003135a147c39c8c551366002c57a801718260e3c117874303e624dc614808b0142081c229863b02b226bc26084d106be296406589130c0a0082005cc13135a00144d9833d006236fc001800b004a31545ec8bc7071e08bc372828d17160c0c01389af0e82127424f8d4513620dcc200803703e634bc6b7891319be1c6c22f82b919ea26845a48d4d0a2a2abc09f8a89034e14e40ba863b025a003c0d1400b800600144d6851f135e001e19e89130e8626cc0508435013e130426c81eb13e1000e4d689b3000a26c400187910142100428f8037000e281c00589af086a130426880bf047a007423f87e906da20f42ce8281046e1c3a005c9b3000e281c012833d135a001400180a10802147c01b81f3136200c4284860512d600644d78435001a13042688301010e00741b6800b067a181448980a106be007c0f989b3040e1234008856301fe012c309820900461b6c3938175025a174436680cd06dd002e48985091362002c065869910e2151c4fc4007935a00140018007002626ba003c9b303e6079c05089ad0802147c01b833d0a12244c302896b002a00644d7843506be003404f84c109a2) (ReplayFast.packedGroup 2 0xb2001c4d300060d244d740039362000c4aa8275000a001c4d8853508422c8c3e5803a800f26c43c8878b02621d943e7859c800b00144d6851f1366001c3c289ae800f000c018885d0c0a26b4002851f014226cc15b89af001a10d404f84c1000e0b7c0128301042a29e2003c85d136600d40f140038006)) (q (ReplayFast.packedGroup 1 0xe0018005004a129c25589b310da258c01e8346800b26bc0018005026a26b2002c9b3135a000c05482bd0aee26c2001c00312fa26bc1a489b10f32) (ReplayFast.packedGroup 0 0x1352000c26980011355000e00184d31355))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008005000008080002000000000000020008000000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008005000008080002000000000000020008000000010200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008005000008080002000000000000020008000000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 87, 101, 157, 175, 183, 204, 206, 219, 231, 235] 0x88008005000008080002000000000000020008000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
