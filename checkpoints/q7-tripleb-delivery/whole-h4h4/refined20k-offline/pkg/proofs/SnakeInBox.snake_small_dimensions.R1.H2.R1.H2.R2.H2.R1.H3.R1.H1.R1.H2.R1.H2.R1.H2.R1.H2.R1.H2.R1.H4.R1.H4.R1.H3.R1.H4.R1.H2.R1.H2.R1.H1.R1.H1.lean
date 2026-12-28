import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2a84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61b435863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2c45788f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc05792f0)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b45588d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61ac2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4e821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11b806)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d234464889)) (.fork (leaf 0x10c163) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc568ab)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc758730c)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x118a2f)) (.fork (leaf 0xfa1742a84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc39857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c658c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744a88d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xbc5712e0)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1de39c678c7)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3746a895)) (.fork (leaf 0x1e61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xcb58f240)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x117197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61b43582b) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb155b2b4)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac33863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e634c59873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021f43d875) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0x108a0f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e88c)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21b43584d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc738af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e899) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023846f8dd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a232462889)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da394568a5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11f88e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842f859) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x103145) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11d80a)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1b435863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac668cb)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xcd593242)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742d84d) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x10d197) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61b43582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e31c61847)) (.fork (leaf 0x10218428821) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x102a03) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2c45782f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc157b2f4)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1762744d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45288d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844f899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb8569236)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3ac568ab)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea35469895)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc8589310)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742a84d) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be35c63857)) (.fork (leaf 0xf21dc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x1762bc5582b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744a81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043f861) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1be17c2781f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x5d03a)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbd5732e4)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b63346588b)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1a233c668cb)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x121812)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21742a84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2744688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb255d2b8)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xd619c31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce31c53867)) (.fork (leaf 0x16625c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2f45688d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xba56d236)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce19c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba35462895)) (.fork (leaf 0xe618c29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13e2644b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xca58d240)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec5588b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023f460881)) (.fork (leaf 0x1822844f89d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846f8a1)) (.fork (leaf 0x13e2444788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb6565234)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d232462889)) (.fork (leaf 0x107163) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a2544681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x20220438841) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de39c578a7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61cc3585b) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x10e1a1) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbf57723a)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1de3ac678cb)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a81d) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61b43584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1be36c6b8d3)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021842c821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2fc588af) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b81f) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e2744d81b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e460881)) (.fork (leaf 0x1822844f899) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb7d68236)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec568ab)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xba1542681d) (leaf 0x123816))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10413f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x1762cc49833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0x13583a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf61d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10c147) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x114a27)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b846))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xbcd722e2)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3182b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xd619c31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744d895) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee39c53867)) (.fork (leaf 0x16625449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc2d7e23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x17a2b45288d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e23c4580f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3b47586b)) (.fork (leaf 0x10e195) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be33c6584f)) (.fork (leaf 0xd618c2582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4e891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8d9)) (.fork (leaf 0x10e18d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb5d64234)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b232462889)) (.fork (leaf 0x103163) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x20220438861) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc578a7)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b452825) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc658523e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842f851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x340380600a113826048020) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3a473867)) (.fork (leaf 0x16224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11d88a)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d636c678cb)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c678cb)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xcdd94242)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x114197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb0d5a2b2)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x104a07) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45788f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e80c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c45688d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2ec578ab)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea35469855)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x120810)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742681d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc39857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1181df)) (.fork (leaf 0x15a2744680d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1d232463889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11f80e)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca33462845)) (.fork (leaf 0x10aa13) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x6704e)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbdd742e6)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b633c658c3)) (.fork (leaf 0x104169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ba36c668cb)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x121892)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61bc3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1131c7)) (.fork (leaf 0xe619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c436851) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16626c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762744d81b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3584f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x4e01c)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xbbd702de)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3946a8c5)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16e2644b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xcad8e240)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e478881)) (.fork (leaf 0x1c22844f89d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846e8a1)) (.fork (leaf 0x15e2444788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xb6d66234)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b234464889)) (.fork (leaf 0x10a163) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2f44e895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220430841) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c5b8a7)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc5388f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x14e29451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbfd782ee)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1ac3182b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xced96242)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf6612b8b1304a10f361ea83d103510efe5278aba87772abc041825f02010ea655a853f03aa069412643a794fa2aea1d0c66f155d0e6e28e84f4873325ec4c28ac6871724941c5437192d62594563436f86de0dc40cb438d831623f41c5c92903550e1e3398aae870b1d745ae875686ff147c04d820686e7147c27a435f9066277c4d7434b89ea0d0e1b58369032d0d061088b010419062e55c88f9031623f219fc36106be065a19ec8b912b90cee198833703510cbe7a38f5684f309e46d0432184f2367a18ec2791b390c6e13c8d9a861f09e46cc4225844a32fa184c22519790c0e1128cba85f3089465c42e5844a32da122c24519610b8e1228cae85c3091465642df848a32aa16ec2451951091e1238c9485b7091c64942d9848e324216bc247191d0b561238c8c85a7002c64242d184d630b2167c26b18550b261358c28857709ac61342b981ee302a124c24917f50ade1248bf88497092c5f6427584962faa11ccbdd04ea08e45e742ab84ea2f2a154caad0c050a9e55485e880a72aac029403d954e00f2152c95916f62572151ca7d1092273a150cab1013a10ac091429d86ce065a14dc6e10eb50a6655b84b5059a0c8a14bc7610da61cda14ac6a90d562b1a149c83113be26c2148c1af0bba231c2e84127824e2ac2146cdb31b6a0a2e42582cf156d09e66ca80011b2d01061888041063109b65598737167e1cd2132cc03180a021e2f380871571091e64481b11915091665286ed194d08fe6608cc3046f1c0455942259966076465a40d581aa2ad20f4cc7518e6311c57d8c48821b31740868c5e8017002c6378c5d18be07fc005824104d631bc0f48c1d185a30fc005826b01ee31bc0f48c7118aa315c6238c49187630ac13c8c1a83ff30c457c8c3283d3317c62e8c1315da3052005c28b044a09ac61782411842099460882491802091c0ff8237047e09140f4800b1eaa3d4c5c8400b80162e7a0f4c1e9175909161228bb6847f08fc5e24237846e2f520ffc1ff17c9091e1238bf2844b09ac12080f70492092c6218c45186230cc6168c1d183e304c60a8c0d17f62fb41368239044a2f345e78bc9177a03e45dd426d97ba2f5c5ec811104d90a2e135824101ee316462d8c47189209dc61f8c2d183e09e66058c0315ca301213bcc49188e30c457a8c3284eb09d45dc81ad177509d61128bbc84db1a0c558426b984606d4612424181ee099460740f784d609b41208239044a2f7c5f08bd9179a2f3c5e48bbd01ee2eea136c24b17dd09ae1248bfc84cb0994125824717e109961248bfe84972f9c0018be884932fd40d78bf6848f07fc1208be283ff08dc0ff8bd2846f08fc11b8bc2847f091411f8bb4848b09141238f531ea22e3a123c00b173909160f48baa848307fc11c8bd083ff08dc0ff8bc0846f08fc11b8bb2847f08fc1208f511e9e2e32120c00b173508fe0f48ba8847307fc1128bbe83ff08dc0ff8bb0846f08dc11c8f4f1e9a2e2a11cc00b173108de0f48ba6844b07fc5d78225046e3d2c7a48b86846f002c5ca422583d22e8a0ffc1ff044a3d347a58b88844b002c5cb41ff974a07a65558ba080172a9c5c9400980122cf400541e580122cec00541e380122ce400541e180122cdc00541db80122ccc005400780122c6c0054005800a2b5c00341d9800a2b5400341b5800a2b4c0034003800a2b44003400180022b3c00141b180022b3400141af80022b2c00141ad80022b2400141ab955a2aa456141a995562a9c56041a395522ab455f4197954e2aac55e419580162a74004419380162a6c004419190c2001a0c7c85f000d063642e80068317216c003418990b2001a0c3c857000d061642a80068307214c003418190a2001a0b8c81d000505b640d800282d7206400141698dea001a0b1c6f3000d0586377800682bf1b14001415d8d86000a0adc6c10005056630b800682af184c00341558c22001a0a8c60f000d053e3068006828f182c00341418b9e000a09ec5cd000504ce2e5800282631724001412f8b86001a096c5c1000d04ae2df8006823b16f400341198b72001a08bc5b7000d044e2da8006821f161400141058b06000a07fc581000503e62bd800281ef15e400140f5800e15dc00240f3800e15d400240f1800e15cc00240e9800e15c400240e7800e15bc00240e5800e15b400240e1800615ac00040df800615a400040dd8006159c00040db8006159400040d18006158c00040c78006158400040bd8012156c00540b98012155c00540b38012155400540b18012154c00540af8012154400540ad8a920022055c52d001102a62948008814f132c00440a588860022051c43d00110286170800481270b74002408d85b60012045c2d90009022616a800480e30a94000406f852e0022036c191000901ae0c7800480d30634002406782ba0002032c1590001018e059800480c302bc002405f815a001202ec0ab0009016e054800480b30294002405781420012024c06f0001010603280048063018c002402f80c20012016c05d000900ae02d8004805300bc000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2acc37f8a0b0e69092e5088509135907fe16c81ff18fa31fc63a8c7303d218040ff8c7d03d231cc63a8c7f0d422ac462f8c63189a092c61880d5186518065578139156231746318c4d04960b26618863f186507fe30082c918be31740ff82c918ba191430086430496313c61a82bb0736099415b82750c2e0aac5e38adb179119161648c5d0c022abc6248c4d0c86092a0ffcc47189a07fc1254643986202fc6194641836e09f412c455b9cae156c72c42fd85fa0c040cb463d92ae2ddc4ae463b99e21da46794637801214ec2a7412982522ac214dc761053518ce1c2834d0eca06aa30bc61717b50b261648c668c17182c78d462f8c163c62300c2c918d109961328c068737180460b42f585e60bd4175839b13e918b604e8289040d12ce26084b3158918a677a8a231ded189670383391c11187e69e87ab1a7d187672b892b1cb1186e00281a88c3335ec1408d788b0f352c6a68d3d1a7e34c458b8d28897f381c4578e08894312fc5178ab687d70c6456c831487a70dc44ae439b944e2ada194c92712462b1a169c39b15750b3e382870b03450a061408ab48573075c0ea819684ef128455d426b8dd61d4a123c3eb12562ae2122c5af0b6209061948ab6844b06b42c3410d8e2e1c3c0d141098db62aca07bc8c71186068a071c3d3079e2b12005c6190c36089412282491946091c16782b9001603dc120826b190a31cc6438c3104ee04246198c3118ea31cc6018c0501c6191c55741099816307c0868c33186231d46398c13182a042433b8ab0821b30b460d8c2b188231540868c6a85730ae461d82d303d23142167c2d303d20b3c62a8c6d0016321a30dc23f199918666678cde85b708fc665424985b618641648c6d04920b3c62b461999060b246338c5d18be320463a8afd18e50b261248c5318a209dc125c239186d092611c82b9187908e616486190c36092412586170471186e1328c088c33180460c46178c2e2ac45ec85b117ad185e5eb805117b118566c380071b11184e6e080051b8518466e788851ba1183e3078ab11d1a10c4745460f9d1610b4746460d95663bac5098eec8c173c5c2848f148c133cdc0f28f3885a33cfc0048f40859f0ae462082d10c02090460e42b9859e182413282b88c13180460d42659806099455780851809181e040807d157225b455746039576119c21f8a4a8c03304c04f8c148bfb31cc63a86b90d6606aa2f8c07b00e517a655c835105620e5a2f3cabb149e294446d84668ba70b1417e82ac8b9f2aec46285b28b9b164439c45598dc21d62204caaf081210042ac83a08b9718742c685868b931bb404f87a5040d04be3ab834d025e06aa2e3c9b116de26ca0a8cab102a20564346434d8ea605843ab4347869a0d1c0d44221841e081c04a81a90442087c56245c38a4a0d8c2e0c573012a06a21b1c1770ae90a761b1829c89f713ec55d45bf957629f4525408b8782022c1e345bd8e662aca2ddc04b0645142652f8509157516e6558868f029e16de34d81aa8b6b06e40dd81968b67296c52845ab895212ac562459b8ce22aba285c50b043607ba1a2c4a9068a0c622ccc1bb00e5161610b81b902ce07ca2c1c0c1018a065a2c0c45508a6065a2bfcab706520cb456e842d156115f655c883512d2231452d85768af72ae447e8b6f11fd053e558868f029e1a2a2bcc33b062515de47c8ab88aeb085c1074573840e08340358571843206a22b7c6b50d6e2b1a2b6c9e113ba276c4ef81ab0d5e1ac4563456b9d9a278c7674569926a24ec0d5405180a216cc55b44698a3e11a22b3c76f0ee22b1a21fc8dd087d159643781a28ac73c742938f1e8ac318844b1455f8c4e23744ac455d8eb62d0c3ac455b925e24b40d545598bc22ae2193c327156d14be4c6852e8aaf33dc68545559a7a087469f45538d3a1a7c252455192022ae20adc13302b6068a222c849145a11122a6cab30ec21be436487348883174c2204549849e2ad22a3c9d116e22752297c80f153114b655987470e9a1cca295ceff03c23c02294c7ef08b613cc55a44cd92e21332279cb0f049d13b636781a289d72ad413d846489d321a44af43d79cae0f5c72c44e79d9a3b3c4f289e70355138e1a984fa89bf38ac71f44dd9d2e076c74c44d5944e27f2265cf210995134e22484f489a32cb427e44cf9086274a266c86908c1123e55b84bd064d12163258653091e12120f1c1e31e55132e0f18f28899327744ed8ac6885b264c2168ab6898b188433644358df21b9c21a44a594f229c456344a189fe2c3427a449d891e1a42248cab30e7e1d243994251956a0944585824c891f2d0c34944858c96194c34844838c36174223dc6d5035511e62838477837a13ea23ac50709f511ce3b1875a88e31d8c3b38ac688d306f428041e39e4a078c79344678f1a1e2c0d14465956a073c12644638dfe27f2230c6211316256a22fcab50fde0714127445d8ea62d843aa445b956a1fbc1ee445982b206aa22bcab30e622d843974445956e22a45ba88a68887094455a438d871a2ae2126c24d1569110646e878d0c4e174221fc8db034510f655b832b16420c9a195c32b156d10ee0f1852e84af095c55a443989f22aea21bc2ef05d2065a21ac1b10f021b34363440b95761e041fbca6114990fce0ba821087d32ad412f81c504a50f960d886cd0e0a1b1a1eec1b704ad)) (q (ReplayFast.packedGroup 6 0x16d40b2477193be27840d545d18bda1742043c087155d1dbe57383948ed7083c57782108ebb141c284866e8eab20b4361474b85620ab23a4cab90a0e01ec1c7447988f22aea0e8c1d303a2065a228c451089e065a3a2c0d308460ff22d9c09b00ee16ca3a1cabb14b619ba3a0c88312ad1cf64b78415157105c60b889ce8e73399473383d71c9638b471b4737957225a42bb439b9da20e6a39aceaf1d851cce7578ebe86373a94741831a8def397473746f59c663932379ce331c8d1bc67068e228ddf0a346fb46dd9bc237da30acde11bf9184630a86108db7350c6ac46cd9a86357a365c2e51a591b2668c8d2c8c33346469942dd85ba342a03cc07919d5185e66a8cea8c2701e4672460d99aa3392305c6090dee39c2304c30f0dea397a187c30f0de63922187c30f0de238d2187c2df0dde389216fc2b70c32383a15bc28d0c2637e2146c28d056e0b7c1878daa851b0a346f142b78bde0adc36e8d708bdf17ac36d8d5a8bd715143668d448a8b0b943658d2e85cb0b943648d1a85cb0b7430b8d0c85bb08fc1728cf8847f01e416e8ce680f30b5411f8cd68067003c00681ad009610dc0194073835e030403c81cd00e511060d785ef08810c2654785ea807f151401f423984720c2213ac23918c609d43068c7a85ab08e416a860918c914ae295860a8df714ac37d47319d923b72397cecb1db51cb67648eda8e573aac75d47299d563ae2393ce7b06411c967298e6a8e433954734471f9ca639a238ece2b1c811c6e7018e188e2f381470c47159c0a386a389c3031bd909e66b282788e23359c13c470d9a76353a384cd391a9d1c1e69d8d508e07344c692400b8016340a184cc6305a908e6184823918710c2661a8c4e85a33cbc16842e39e5a0b4216dcf2f1e650aae7968f3283ff07fc676400b83fe002c6774249855633620ffc70305b60c2417181ff04923282381c2ab19b91c061558cda85a33cc416841e39e46078a305cf130c151bee788860a8c5f3c3c317460f9e1a18ba295cee90a55165e772859687373b841cd43219d120c8218ece870639137674284dd0c1e3a4226ec4dd1d391bde72d86f59c8a1bce71886f19c421bbe70586199bea184e1468dde860736c418142f99b5e0be2170cdad05c118466d482de851b0c3c30886131b4e0a346db46138c263712308c6111ba509e66bb827885af35d416b42bb9ae60aea30acd6f056d0c3e36e830f0c2a35b430c8d7c8c2b18546c546dd9aae1b6e6a086cd9a561b2e68b86c99a12185e67a82e599c60b7611f8cd285ab31e413a423f8c1a08fc17282dd193631dc16a423f847e3312306cc610c1330d4625426597920992197cbc704c90b4619782d10c123cf2168c2d11e890cbe197860d0c123cea306c2d11e8514ae2958efd0c1a3bca295c52b1e0d165e2cb8efb0c1a3bc22cbc52b1e090e6e1cd8ef90c1a3bba1cdc52b1e050c86190860f1d290c8626e8ea0863b0c743078e92863b137474f431b8636183c747431b89ba3a6a181c30306360a346df431b8c263732181c6111bb50be617c8303051a36f2181c6131b950be63088dd885c30b8417c828d1b750be63098dc885c318446eb42df85be0b841468db885c3184c6e342df8c22375213cc27905be18646c242df8c2a364a16bc32105ae18646c142d78c2a364215dc31d057618646c042bb8c2a363a15bc31b056e18646bf42b78c2a3632155c2ab060607fc64f82e0855708fc664427584ea0be416f82d7193909d611f8cc684cb0aec1cd8265056e09d415586168077165c01d8aae8d8f1b443c0868a88633a0473f84311cfe1054740443192de2ae2216c42d08622ac21a5cabb0a360d2a362cabb0a3e0d2a2ccc1af012e16620b2c1b1033605e40b246c3800221dc42188228ba306bc2eb85d08ab31d842ac46c1835e01dc03945d38002174a204c4070811173655987650b991afe5598a070db61cda2e5c1ad0b9517c60d7809b00e516ce0d785988aeb16cc55d456f82ea15d22b6c9db13ba15bc2b6417b836206640bd81648013002454c4485890a2ac2297c0090a5d11162228ab6890706bc2414297852e2aca1b6cabb06da0dca1eecab504be0f722a7c0cb035e02641aa81c30be114e625c8009084a14e42a746bd87962bac1e2466d955e19b45a3838689ff25645aa896084a72ad42a48b0304a513e655d84ff162613e205ac1b5016913f627e8aba89eb13d455d46bb8e722aca1c7c38f15711ae6000882283c3078451c46b1800a21922a5c8a7156d07960f2854a82030404557466b8cd62aba334c669155d1abe3368aae8d5723ec55c42ad80020ab2154c09f05511aa647e8ab88b8b000c2e2469791522ada34ac8ab156d1a4e0d8816487230e4455c439387262ae21cbc3971571111e0ed8446872b0e5455c469183b21bda347c1af00e503ee07d8aae81fb03f4557410382062aba346c1ad00650b9e00282e68d1706c4363429f800e0a7a192c325156d1a2639a8ab28d0f1cdc55946858e622aca341c1e515250cb61968ab686470c8c55b4681949e2aea33bc009153119ce5258aba8ce3294455d466f949a2aea092c1251561048e0918ab089ef13dc55d466784a62ad212ac25515690f661ec8ab48ccb1a445584663835e174232fc695156119363458ab08c8f1a4c55846458d1a2ac2321c68f15611806004854e85b3) (q (ReplayFast.packedGroup 6 0x23fe55b82ed053123f612a8af3049923ee3b889d48c7b23444c3863c91f32adc1208b1f064d127624e8ab091ef29f42ba451584fa086c28a809d041923ce067868c903f231440f48f1832e160c34645ad8b5a23b637e858d0449238655789710b2a1aba46fc8c511b325b44ac48d78dfa172a3d7cd3d0f5e34fa189c315163a0c4a465c73d12b9230642d8eb4883f02741e2440f856606a209ac4a90b5604d4207841f088d22fe18c831500761cf433548af963a0e4a456c5e1035504960918af1024922ae37686929153176c41681a2878b0f1c58f83c4914f05e410348a5809e123a451c28b059a227e4eb8b5d13a1021e52d889c810b021404344a1864e0cac250828b139d22764d78b59136915e617685789137211c35c44459306111244bc20f15d2082a44ac04f1561224e51087df90e61f7a448c03906250a8e51682a2826304c40d1488f887e294a445ca7d14a5222655c887987260e5c03d82b1032d02fe05f863f156121b66f88ab71c22384c25f8ddd0db91e9631a87a490d72aec0e7837290030d3c064842110011dbe215809d078117a61a882b10ede17a22dbc6990b6d191e55886431692191a036c1eb00da07ba433c2b3063104de2d78642826b04d409b8ac482e7059c0b9869285970d44165874a90cb2acc36c8a070d091996140827d0cc9218e55d8a7f149521860f482d5100631723f8c507071d0fb639e842d07da2582393c1d9035518a655c87f10d5510c6218872686373a8c218831a873718a41cd44dd88621372380c32f0e0118463e38610851b0cbc3e38265051a37f2170c7c705c117ae19782650bd6357a17cc7c705f11c4e3e3871284930cbc124407984ca0cbc03c41ff865e07fa15bc32f0f8e099415b46ef84ca0cbc3e386ee8d970cbc13286ca8a8b0cbc1328544861f09943e3832f061d0b7e132832f0f8e0b7c711461384ca0cbc30945ef865e09942f7485f84ca0cbc2f58d5885bb0cbc13282dc847f0cbc132823e85ab0cbc13282d483d30cbc13281e885cb0cbc13282e51a651c0e00587028a5718a429546fb8c521bea2cbc6290b2d1cae751872a8e533a8c394431d88620c72190c4311cfa0c8242ecea31d4d216e7518ea890b305f434943dd956a09f41ee419d833206740cb4857834a069c0cb48518aaa352a3d8cab101d216842dc45cd956617342c8876510a11ebe3d887af035504a60d58771107a274a093cab1085604a409380990096065a42ac8cb119a068a429c09303511aee55986bb10a32d642de484f956e16bc516854a87c30a04404820c87b70f6c1f08ac4909b0cdc01c831684a72ad412f825288ef2aec28f8476909731d43508c7284eb2ae471783d704e90826292817f041121163b885469083042436c81f290771dc44d94839905a26da41bc54312b9205e40b81a290632ad40cf827b04a920be41981aa90532ad413e80bb0ccd209e132832f047e18ec2ab48258626208e19983351589208604180850aed207e4b489588b1716742c58224903b01f410c81f2903709ec12b481583c6183c26588149033032412f854104a515fe145857e902f296c409c82d1359002e1978ccf1026002a197cc9702123262132cab304ca00ec19748159e6a0b42409c24903fd17e631a85f90cc5204625a84a6900f18e42d38366806b010c01a868c8343067c0d089f6900b29fc52943cb885a261c1e5480398ea04e46394187830e2752400c40307f904c641589ac81f304c407c81a28fff18d431c81a28ffb068c37483e482271994089864c8ff72d1435747f38d3a1a7c56347f1968e15423f1cab10356168c2dc45f395621a642f98664896f12dc25347e18bf2120a3efca0b08c51f7655a819f05060942352cab314221b6422b4415956e289c2d7854a858f0b1c156408f882a25e455c4075811e01d20c3c187139d191635286a3158d054632281508f872ad413d87c28fb71d840d5464582aa051c32242759c6e08e67258e6083d308e40f482748fb33844080cde51bf500c6080803101f91f5e72b83e31cb11f563e085bc8fa71b844ea81690eb51f467588ec08f9f20fc0d547bd8f7a1a222b4c26b0dd6054a131cd151a39073672b85691cb1055e2a881570aed072e0e581cd032d070e0e081c3032d0976131825d15891f363758a2104d6054e08b875a82a30544354414d98ea31cc0a6815303511f2e34581a28f93393c732407580ea1a3a3e3cda3056a36923e2cab505061f0e0cf824c88cb09f423247c19402282456347bf859e27da3decb570b791eee510826a848f091c0d447b9944a19da3dbc6f90dfa068a3dacd1d1a611ece558898f156217fc2d7864c82c726b40b189b48f5b2ac434c85f50cc91eae55d81c50f4f141c27b47a58bf6198a3d1c4af094d1e8655789750b2a1e7e55785e50fce19aa3cdc6ff15651e66292817f0c590476096811d0d5d0ad641c82b515711e5e4b3897309911e5641786c28f27082c57f820c853b06940d3829c8f232aec28f82768f1f2aec28f84788f13296c55d8509037a13ea3c3c1590af505d610b81750ed51e16557856d0ee21644336469584f60962097c54b0d2a060c097458f870a1d9c3b184a486cf163c11240c386ce030c2d9477f843202541054737957220d439b477d955e178434c83a0831b26cc0c689ac8ef720ac35c47738a3e149c33945b5832e) (ReplayFast.packedGroup 6 0x5ee228817a8693274c5b989d48287050c1a4844687ff0ffc20243df87be24d43934ae3859a14943b743479c0e0d1c7044ae1813a0f0a56ec2bb1a8e3572500ce071402382256dc4a10e7a0fc41524ad986a2065a56bc9411d610f0e1e08b2b07852b46568867295ab1bac4ec42bb90b60aea181c85b0605184642d861085af216c16b471190b61c4213cc85b04f10ade42d82b68ddf216c37742df90b60b7a569ca7f14892b465b48670959f29543f949198c422462566cab903520f341598394959718844b889628e4f1c9c0d442bd857a0ab2564c0c9155d2b0e55a827b04992b0655a81c504be283255fcab50a7e2a8a55ec401069e0ff2556caaf12ea165433543f7957623141fb4aab83920dac04c86c09553187472142639a96161c30f8262954f142452e81ea930316944c04aa5895a171a551cab510622bcc3e148b39c0e22cc70449ab8aaa351a325c4ad1355192632586490d751ece3d988091561079628281e49543296c4454a9f8b4a1d943ab48ad915a2ae254ec7db0db209b254dc27d041a01ac1034a3f896a11ba49cc5fb0c9922b6456838c8b4f169c13547cb9572249451f46f98ee220fc4eb40dd84fa081a068c0d101ba1be436786e50f950246048893889d3260c2744a99843608545624a9790e625a427f42918f060a4254ac6ed041d2a4e37f8ab29523085c0bb8896951f2adc1968add04811ea63c0878303451b4e36987a90ec21a42546cab70986013c19146e985020fa2345c6e90d15207e439881e9473281c559477d955e28e459f877c8f7f1efc55d485b9ad609a46b441ff90b607fc5428ce883ff07fc67f4a8599e233cc5838ce086af387c70e835711922ae253bc6d9106a26b2356c50914b60e4a353c6a70d5a06aa0a0c14102be068a42cc1b9089a2162089c5ff02250afe15f82ac94db21cc5108a0513f91e9e55d833f0f4d016e0d485710102016602d806300b202d2534c9fb16ca27d2279c9cb1d79110e55a84f30885299e55c896f0d5123661a9891f11b22ae252fca850ced11962328ab487930d4c07183c892af128421f89568d2b06dc34a4a519282293e7308e630c3a390c3794a4d944e118a525cab504be160c2a44a4994421f6c37f875e8d0f288422e45b195661d8436a868680a316c40288ab0948b1bac51089ce9487020c0f54a4186ae231455c4a3f906618a22e5c0db0b9510162028ac492572ad412f80c90a91215642a892a947328e4557426b901209aa51cc5e10d32166a417ca5b0ee220ec04386d5105d112e225844d0c7d28de7698596946b07c457381f28f7f23143df4a33956a034c3ee45cb859e172a518cd3d045e34fa517cab9072a2b9c1cb4a298a1a079247fc42d11fd288e440888308cd286e5038a179442118a506cab50a922bdc12a47bf94b62092386ca070f7d1c1e38687071a7a34fc69a8b171a511abe29f858109e9055635781550cd5266612f81c504b124ce0e78828904b2aec3378b6d0ce1206e55a819f10351cae2d588248e5321cc499424f849e2ad2190c3210e550b86190872885770aec170485b83fe3402395c85b0e55182e42d8eb689bb137472e8e7486070c6c3e38265065e182a17cc2f90f8e0c0c6f7485d85f237aa3f7c2f91bd1137626e885c863b39e418e463f81ae2662311c0d50c462ac2250c0d50c7e2ac2134cab304d21fbc557443d887a128236bc0e70dad0b1e00a82c69417150c12f80c9033e1a52267c843099e2d7c4eb4807884210b421589f11561002651280088dfb1bf440347b181ce1ec246bcabb14b629321ddcaaf08060eea3fec0e10ff90b2e178844b0595234e2d388d68f4b234c3d24a0191620d1c459872691fb23f455a475591861d52153c085054d185e380861693e325b4310895c93cf220c44081a293cb29f433849c9956616545058456814f029c56249c39576160427b49bd8b020ab24ddca5b157526a673b831c934b28841a649a3809a1a324cfc26104b62b124cec1a3021a1b943ba86d0858f1144163499b94b619c24ccc0d9032d265e2ca803b0621265645e8aba8daf1dc436b89ae8da31b44345421184f605e41084993830e06aa45dc8bb108e24aa4c4cabb0a8213ea4c0c7650eb10d0613e834092fb29b43414979907e1f340d5495584be07ba081c7fd034503ee0818af301f5109e21383fc8ffb037406887750ff90cf64b6833c92a7032c0678196886310c4394494b92da257202cc05700b207ba4a1ce611283217473984dc8acf33c42b38cf2927f0194109406380be018c0f7405b80b601840f749398042006413e8572926f2abc1d08b3f0b351f6e3b287da9267221443d831910462ada0b4c169035504fe010801f18ea31cc0a6813f155e212c558493190f6262c4ab492f94d21a0a496c87b121d24ae41686b89247381c5948e088def1bdc18d491f91920d4c55c456590ea159248dcabb09ee2cbc27e491993161ace4b68962827304e43598aae90c31c3c51089f88c63240c0d1888112ad02fe05f8631186607a462f8c5d109602ec62382d4817f2abc62480bf1866218248bc6d9140e26b248acab30b2a1fbc342405d83d601740f849139a62351a488caaf18922182487c96116a2255a004c80f001115c610b8570826b208c09a490d86b6241628385009207233c46981a29203297441d48f1834e003417b803711e1)))) (q (q (ReplayFast.packedGroup 6 0x2a6a1fbcabb0f520fda029c05100a50ab616282ac903f144428184fa8bdf17bc30847d38fa6264a3eac83514b6055a3a1cecd13c63b3a18ac315032d1bc61b2840701920ff2092c09d02491a3601b868c8ddf260c43d8960882f099c20b81e48c8302ec12f86408d0b1bbc31286f08ceb144c307c50309f916f636e86f08aa3032405d84a112622ac20c0c18503021542294c833136d125643989fc844f34f41138d3e80df093403785488467014434640a3956a06dc249849701461884558862304fa0932051c96d014503b60ba85c081d72acc23887d481472ad40db823301da14a455980a3103e2adc25e84970926125423e88df13e62ad41348a2104aa2834075828115621df420480e9134903b611988c5156a16f40e280ec8b7b2acc2de80a304d208cc24b849304aa2834495828115621df45598ab10dfe288420480e9134916f625e8ab7092628cc3078ab086eb279c46f424f84fa034c12640ed837e1d0a051c0a310f62acc5108a0708c5028e05181b71569028e55b8233049e08cc1ba8ab7097203b455986ff046611f424a8497092627b405180ed0cea2ad2051c81f110622045118ab5141a03ac28a825b04c2028c411803b0b7a22fa1bac68511bd093e12788df156a03b424b849301a609f4128424f84662ad424b8493091a125423e84b90f4603b45598375103e231442d81b50bc2093c52d8b24849f145404e8773049e2a6c19d88be90b708cc4f68ab30dfe0974417437595661bfc4f6825d0466124c246849508fa2314417874306ea147c486468581da125c2498ab501a609f4128467581a6125c249827d04a116f60ad868481db08cc4628ab304661bfc5588ab5092e124c24a847d036e16f440f84ff13da0974075877d105d03ae12f854901da03aa2decab1156608cc24b849312561df42de46338b221a6c33645bd95661bfc50385cd105d14a646282a481d703ac18843a190b60e82204c29b03561684319437386ca0dca138c27104b609521bac5e10af6056433a8409132d058655989e10daa0d240b0826c86db0a0447e435786ca236212ecab30eca16442de423395762ad40e78493091a0db4119896d0f220d944ac4233892e124c246849508fa21ec55b84bd097221cc4f98ab3140e2aec55a81cf06da25b43c8891b08f20d9428485050a0625743e3823304d214a459f8255141a09bc558872901460d5c07680250b361b142ed81b113cd08ce55a8ab30b9a16c40d585e106ea15ec221815904be08ca127cab507d602ec199825d049d0dd62f08791164e03b41ba8a6702b208ca593c311132e03ac0aa4b25918a237c5118804964318842328ab091632d7c4584b1d905a26d258dc1090b8d2bf643d87e39316257a1d0c8b10fc5046608c83a08fb3022c2b946e59be62adc6ee86250fb11b4638786e50da12a861c585e10af520562cb8814946f1bb4084869293e32ad40db8830934b281c4174919917a2a82458c0e901e619f23f1c5f30fc5217e76b8ec1146e205242dc0e701e219f23f0c5db0fc11f1e4198af68d7320b442186b88dc71f2c45645758a4e147c2ba422f9a7a08bc69f467f8b6e1ec42d08b4b0cbd19f63b889d70a8e20f437181aa8c1f21ec48c42338cda2bc4047c233011e0e82304c6ef0de10d5e33e85b70cfe2692197c8b103550c561a185d2814f183c26540a386220c5405180a68637261c4af43039172261c4f840d586ae035457e830284cb0d5c06a8afd10b60c6c3e38265065e1824737482795fa035441346f186ae1bc2146cafd01aa216c14645eb81aa2bf42f5471d86ae1c7226fc35709bd01e606a80788ddf035457e86ee8d97035457e86ca8a8b035457e8544861f0d5c57e80d510b60c3a309c0d50c2517be06a8afd0bdd1c0e06a8afd10bd0b7606a8afd05b908fe06a823e83d303540f4455795fa155a172cafd01aa0b922b1cafd0e05002e57e800b1a26349a0f1c56303c5132e2b184ca96330d5c7134b1795fa344258acafd1a1d2c4e1ab8e2896231b844f08348811f023c18844159512291216fc98f08290ade57e835701aa0adc3788b0105bd20562b186fb102909de55d8277038e0d0a587c2b507d52c3655d88c50e8504be2d7814f025d1b3636682ba96171bb43a94b079562262c09b4b03885218020bfc17f0ed52b9e41a8ae6960337c44918df28b0f34dc2c348a5914a2ada119c3a116820e1a117c233045e06a2545c51b15162912354cab9117225b43544afd9a0a06fc68348519a5234d44284ad79d82398456b478f869e2aec2a0878e95f725444a2855095f32304762487790ee21f40d14af793be26d257acab504fa254c3334af38db61842578c03b156501ce04d835500e52bbe0cb8583068617c229cc53915db0bb44118ac5095e0cb22d6c62b10fa16b2575c6f30ded06464ef889c8307060c0c8889e844734f41118d3e95d334542aa8d1d12251ee64c687b892232adc215804f156e12f4176832285ab03545588c5d109608fa164c0d505aa244206acc3118660b2406a8ab09357347c69889aa89c7147c27140dd813a0372302c7ef1bfd0c26184860488f3147c1a9850708722cd423c422b867608ac41142d585aa07a44258c5e95cf2ae44b485508dfb21d437e4ae58c7e108455e4695833e1a52454cab90c5222a42bd4727956600ec35d444785020942202c5411255) (ReplayFast.packedGroup 6 0x1dbe2648a0f125d13e628f876e864b2c8c19244519576146c22884f8915f2ddc4f345d388a6174a02fca2113f1015e02f8057078d06760ce89a287232ae4457839084c734744288d3704c5081e37686eb040d2c4e5168b1285cb18845b140ad85921c046748b331a3e0b94056855693ef281c4fb4ba993823af215dc54505751c0e69487028ef7210c3bd4ba7957610fc3374ba595721b043478aaf010a25b42bd4ba3801a0cfc0fec07b0d1d07d631d8ab2824707f40fa81228b7f2aec46885be8ac325c44688560964b0b3c4fe4829956a097c0db882895df34546948555164924be4b5892e8aaf0b243808ce9166618342ab8aef1a2a15142aa86cc92eb215c3204669955e25d42ca8668974310ac14c4b9f9576296c3374b7582ea2e245ba4acb8aca2b2a556c5db155908860bc8220973b25a42b284fe97372d043794425884a146431b48a1851622841914b999066064220cc04d032d0ff620c83fc972f16dc49b4b8986622e225caca0704592e4e26f871e972306f43c94977941e25da5c7c5db126d14c6254833507d5105e2988416971b1b3c4d64b8b8aca2562114c331066e08a2116c6d513c2171a114c22d04512e26160832c970f22e4531892715cd2e163b2868894ef29bc53b447b8ee226cc3e3847a9703208c2d5831894ef284453b4b038a462c0a02cc57100b206a24cdca07135923de55d88bd11ed08c64cd8aba843f087c411422d846208b40d4450f8b02129a095c4490a1d0496558804f05120492046c5910cda04ac35d40898daa27844d8407d81120234120405980fa01622c5c58b034515de4d6815b0aed2dfe28b8ac496fb014447c429593b6277414a4b7b8a2e2c0a1bcc38906f213da4afc9690aca257a489cd1d1226236220bc4ab082d2de630b863b16652dde36789ac933314fc05d8998824b2ac4215812496eb1704023c04716e30cdc47c4b5f88420ff24ccc19f050626625accd4705ad2cfe4eb8b5f13a52c863f78b2085f70b2417d4a9b9c2a1c72543caf30c3e08aa25fc4bf1bb90bee30b8b32855b0bec156498f956e37cc3128b3e8cef2614543880b0ced0b466f28a9a83c7078c16847e392da1f8a3d9c4a101761eca427cab71092263c42742bb8d9a2d6415d426b8b5e053a07fc0ff021e09aa2f5c0e70bd52dbe730831c96db0d4c3d544eb956a18fc275423f8bfa08fa58ac85d1bfd0c562c083148a4329f42908b1496d7141c1a984688fc718843f14b4f8a12296c48d42e38a12296c27b41878dd6061a155c2ab05c52c4e3758b12916322c45a74b5d92a62d7223ac35308e92d9e2ed857684ef146c13b834a8d4f31d43538c72884f0bac2134b3b83d21832590cdff162f38545724b1586b611d2307c507010607ba287c50f0c1d294637a8a5096272a2442489ce95df345468e861916752b5e7288e64845734542a2855515e508a61158229104523c607880e511591d5e56b8ed283ab16843ab417b83aa004c0bd485581b6038442a4405956a071420240d181c21e2c06847118022003c47842f98e220be213cc27905f11c4e388871285b709e438941e383c60b6a155c1e305551c76589871c95db2c4c71e4ae5962638ea0ffc1ff162d0b5e6b182d6955733f458a4a0b95da2ada09ac4ab026924ce1758ae491ff072c57746af8d5e2aea40fc81f157518ce3198aae8fab1f5455c46758cea2aea44ac4a1164111e623c8aba89c7138c55d47b993062adc2168987112a0c9a2e5c9331569031e06385ca8daf03c436b4775931623fa163c011058d17a62f48ab88da306dc50545dd918e1772365c7750da1050640787b8816f02dc5554105820a0502308c6cb0c212d5e4a086f51cc1053663a8c7316ae05322ccc07b0b3125de4bb892e8e071c0c3084b65810202d2197c32f0d6126ae6a386cc815b02b44d546b187161dc435881aa8cff04240f545eb956203a433f4005800a15c215dc5eb05752d8e4c3895c96c3189c31581a2925b260c49646c78dce1b1a4b7c5570c311b6e4b784130af51b2e36585550db5158643989870ac10b7e55b887b05bd22ee44088ba908f2a244238a44969317ec24e46b1907e20cc35842df956e212416f423984720c7258cce13163128ce2a08b48815b2d646a340a9815a02a456246e58dca28ca0a2cc75028a31ca5aec28304b11dde3bb8ab096b3187c6944b47968e18425abc0050d4d2d562fe8684824b04945584b5393be20f44eb4b518f6206aa5a7c0f501d203cc0944b4b8c163b125a4c42105d61bc25a3cb270db52d160e784e29683377455b8df30c4a16f2459ce071c1222cc19749238b46191a08cc1190cd521b658c892310d92cfe6fd8b2c967b09cc0e18258967715546a34b3992d221cc4ac4b379ac20b5a1f1cecd13c63b3a1efc3e307bd2cce67d8b1496630cc443345f98a0614022eec5dd0bf12cb67088b1896572aec53087830cdd1dde14482a0852b0a543b8462d8c1a155a2fcc7770bf10f7655a80bb07b90b9e19882e6837306e40bc862c9653155c68f4b278aae1b22317ce571cb21f5c1ef44cb8c5e132a49dcde71bf50f7e49d83de9617178449d857a84172c2c1054b258d922bca54dcdfb1c96299e7088a33963238da3e9c217041515a62b487d2936f1dc44e94993850217024b0ce4b1285243652d8a5291b3357415d48bf8aae347c698485b813a)) (q (ReplayFast.packedGroup 6 0xc1607988f085af2b9c55c42ad9576134427a42a986d2174a153cb87157109d621688a0848f1fb44bb417b801e05ea11dc2471cad060e5bc8ab282bb02041c8414793ca2aea06ccab905660f4451740d785e60bac55b8a27110a1e6c4fa402f865a00bc19140bf8ee206ac41f889e815700ac55940a1936628dc4ea409381c628ba044ca0f14b20c2203cca1903c1018e5468ab8805725444a28063005601e45588a2110f625341fa88850942281c05080ab017e2abc49b869f01121bfc4fc809314b2295451d8009028e11c406b8ab713d207840c18339096a228c19640d78b6e1b541364093955e24dc34d8699140e19c4184883b0ee2154c36a889d0ece06ac0c481e08113018c55a81b712a200ac03c8ab10d3e21ec55b83f907f60fd4442866f0ce6024c2848a590a4e18fc0d889e709061e9404f867b0cf20f041e280890dfe163a05fc0c9156902ae55a894500c600ac0508a0700f22ac41fd84a1019224dc0648aaf0d361a644178b6b157102861fc83fb0f2101e60698ab480572ad4510802b0896281c37f89f8805728840648aaf01a62ac44a28063094224dc34d869901ae0364055887b156e21cc4a683f912a20fd41f888850056032462380bf0e02034c62e8ab1155e212c03c84a1126e1a7434d869f0d3207fc1f88a7914e21f040508a7f14fa390c6948a7114f2139c75e800b01a62ac40648aaf109631746238ab70c4a37cc6ee8a3d1e123ab44178a5d14b22ae47178d150ace0f5c2aa8d2116661c244288ae9199e1c4c16b88270e361fbc36484df1bfe1b3438f8e151bca2b944c78e4f04ea1ce418e82e111821cb4762885f09ba1bcc5a08aef1aa9028618484a501422abc49b869b0d32120441d87710daa22742db82b50312265c0f087230cd5028637f89f8805708ec4f6848d09021604015882f0ce61dc447d81bf1446275c376815d113202844f380510ae204f432682810ed508ee50386ff13f108d60ec855a828f2964567411d8daa09b2055cab51576035c06c8a070b02288437f89f880c7018c55a4093858a1d2c5cf8ab880cf0cec033408987460e94280867314fe09ec4534067956e0cac56f832c80c7047406980c907f20fc425080630112018c06480d3155e035c1fd84a10bb617844a88067129a220c37f8a21140e024c4fc408992a2019c557894d128a220c37f8a0715620c240a389df13c202ac2db808881572ae404289df13b61dc43ed82a70b22173434485070155051e55c8085113a26cc15a816b071e056c3ae40ab84d219fa049cb990fb62ac4557847b0f6218cc2c8828104d2095438c88570d1200042764071940e11ea033c1bf038a19ba031c3fb07f2142403381b709ee296c15484a107e20fec1fc80c901a621ec08e80670a1202141c9838f01260ad455c81b709ee2adc557894d07ea22140388063047627b40558811096a27cc2e682b1060a051c31f832d021211b434940ab87e2021428483f9071e0ad41fd80670942253406480d310f62adc08e8951036e13dc55c8393155e024c441807100c608ec4f68a21046a098412d83f5110227cc2e682b1028e18fc084815b134e1a4c0f686ed0156274c3b983cf051614e2154c6ff1442281c4fc406381260ad42848aaf010a2a9c0368063021206a400189ed028f26c422b87710ca202260a3849c80e314240428269090a2a9c0368063028e04240d480030ee227b44d84067910603240698aaf023a035c06c894d128a254425082ad0b0215e44f685d909420fc44a883f9129a03240698aaf156221ec08e82ad07ea036406b8581036e15e44f68abb010a14243568a59071e0ad403880890c7e06c40338aa703da09a42ef89c911c21b5c4d385b714321d9c15446d795762abc56588e10266154c33945df812622142468481005615c22ecc66f06120a9c4ed89b5136605ac0ad43098fda1a0a154c8b503c10a9e55d8ab1104a19bc338813314fa154c24e8147054e0c24154457995762abc46b85e114b62e643ed888113da27cc0ad826c855b1bfc503805e823b21ec55b80c9155e25144a884a10bb217942ef82ad110621840648aaf0fce034c55880d701b2160455d86d914ba15e40b589af03221b5c3b887db0b6e16442d0811c90c3279c5038860855b22044418ab907f2068c0d8863f05620ab208ec11d0b8915e62c08abb0f5219ba15ec2af057900ae55b801900360cdc2bc802b064d2ece55c8083071e0e4c036809300b12ec61348666902b3b4c784881490bf3ab442f47d784d227c2123ce590fae091a433c6d51075217e758885e8df303cc0748a210df1028655c82b310ce0284517485f9d7a15ac42f4a8d85620e3a432c2ff156d1f1655987e710c9130e13e81cb04990c9655b84c3009e0c94546432f865e2ada15ccab50572254c3e249bd937a065a5d7cab9082600e45664899851622641914299956e108414c4bad943e21ec53446818a12141c3404bab802e00441a1851f078118b66708ab3199e18ec3164a4384be141c0e28a4291370714283806c905720ac44d477995761de453f83be96ef14fc55a47df94421f7a5b1c61d1c5d2c8e51689ce857f0abc15f439b8e660e6a46cc0ad11b1268e731894088b3046422c4607956e2a440d4833b05862a3a207c73d15720f341c883970c0e103a1e5c3d105820f2a361c1a3087e1b0a497c281040d) (q (ReplayFast.packedGroup 6 0x1c0601e8d22801700f400541ff83fe348230cc1ff1a45185e0ff800a88db11b430c454b88da347a164c2c90c2d1296164870083d307a430b42bb8a860a745af415d82ba2ae2059c0e10a9502be05780b2833718d425240ad815a0aea046c08d155d059e0cd81668ff70bfc3fd4341813a0d02345c8b51569198e4f28aba86e70dcc55d405b803e016a242c635090910be143842e85df29f4331419d85de06721aec78b0d150336066835c81f703ec557443995a22aea0e9cabb0a3e074c1b584388243014414081210c851f8646687e08b37166c557419588722aea00ec2c10039064e0c98194905721bc467882a8e931c1c3a44279966e09e23a4c74904f1031e43f80c68b5307a438040c78b52031a381cd290aaa203a05ccccf049207fc6aa82db0e0602e23a5c1ff0e07002c691870686a30d443a546018b4229222fcc9e713f9166628885f88a8b1514381435d86ba16620e4c013039110ce4538ab6851f0a3c21986008e072a1c381461b827e051430d85fc8eef1bd452744cb9562013c3bb439b8736132a349c507105a2ae219fcabb067e1eaa0b7c1950991059e0b3816f08aa1a4a450ca6f102521b64508aba8a6338bc55c86f50a610556557859502a921a64c7886d165913b610c83d509d91dee43488db0ef5247e48f890d94822aea482c4a1049923c655d8365131123863758b2291b3141c46c46ef91721bba46ccb770892140236ecb2d16322c0436e48d78002215a3cec1bf05021e742e044519576141c22847e18f1a1f823c8c97b0f2123564ed81e0916f112429f88b691972d2455848b7838a1dca45ac5431255142e041850a8ff7150c400459b8ff6166a1caca9f16b626021c7c0cb0b3104e62938a7d055902a663a8c73027e04e450040a5871e0e5405280a88ee70d4c3b948ab9566281c13648a188921cf2438cdf3156e189438d46c1904623e205ccccf0171177e2ef8ab48307070c36040b99566060c0f48c5d0592311c1ee8a070171217e670863b11411d261318b368d9321c4415443989f62cd421c448591ba121202dc0190042016a0aec3cd02ba06a2241c4830d911256176804681bb149c06e444f802e004455d844f069500a6014885e84771c3c24a4235846a08ea38bcab906c21d2238ac7150e2e2c046ff4137826e2ac2453c04f097a0c8a2a5cab71316210c43b854a914710ac04e82c517551836164860c89d3240c27446b391721aca450cce916652266557896d0c4e2e3a02bc35300ad22463108c4890cf220c06347b18892227a1b9c53d06e51e4e3fc847280cf2adc010802300cd0076011801d0f61082e3c9820a88772b144f1843a898b2abc2db84c490cb09bc13f8ac48b8b1d942e2480f9a6a352a39cc8730e711b7e3fc880f158d114655d835308a11b4e36f86d290c32aec0e7873c90bf009c191483b94422752413c58116d5207655c83530a0e0e42033c42100cd20664418ba68bdf34542aa85ee90072e540d547ed867609123e0c8910ae11ef64b5896508e110462088a288d47288456a42958ee22cfa0cac1950d460a5202bcab9079a06a402b83908f630f3415982e6885310a456240dd94fe03723d2c1b5029e1e8619d8b7c8ba31744417479192ce25723b9c51b1209134e2698aba8edb278437089d28ecf2db455d475d957621ac59782ac8e970b143a5475b91721d7455c4147828e2aea35fc75b0d7e22aa3aec8d111aa1eaa274c97109d1194632b86510af51cf655d851d05591cee3b883488bab068c2b285d4858716dc222424186760b0c1204601898e1802356c3310d591ce64ad8b8312b11c8e36c873a87e7085c1f946f194422c42033cab705d6019a36bcab9079a0e42047c387011d1b364ad895d11ba279a354c9270d510f2640383f8844b220c112411182220f2227fc28b059a2b4a1f7c28b1489089e1f7873d09fd088e11382228d5b0acc18b46898042008c55b82ed06760b0c25a8a8e89a7146c269417982f21daa334caaf0f421f9c2f28b4d0cd119ee50989ac8cf32acc2ca86a484471ebc0018223035119ae2d087650709109613f84b9084901e645b876d00f10fee028804b07f5198e55d8527039e13f22fbc5f7125224820cec0c5006e067231bc637110227ea31bc2cf13f118b64988b391be6377430245df838a2062259c53716f50fde440888307ed02e637f8a2113f102ce05c80b309662dea2eccab30dfe1f6c3de45d5920620aa2e9c0d10345163e041889a885f10bc31b44bb896212ec56245798db2281c0c643bb95920eea107c2811012083a26ac87b09a9159e510829a8ab71004465455390ce06aa0a3ca7d028e2da43394539928214c61eb8e6089ef06fc47e41cb956a072c55144ed812a2d921eecab510522c141ee44e7950222f448644d18dfe017a1c3caf1070d130e2888b7e894b2abc4b685db172d12162ea85ed0cc50a66432829889070b243164475836e097c40e446d904e2aca225c0f301e2200c3538ab0888b2ac4310898709390fee2228ab6807b07fc667824880772acc01d803c87f32dd455b43f585da2e0215dc2bb0aad02360468ab287e3096c59e408f811e2aba16ec4c3156902b616e80ac833b00440ce43d185ba236213bc27715750f062a086f0839307245d143a597122ada195cba1156d0c761768530825704ac55d4047808e2ada184c4751575) (ReplayFast.packedGroup 6 0x28b4375845c887318bc37b417d956a09f40db817c846b08d43ab41259dae04921a7c34f0a8615ba109c4cd1bb9077655b840b156505f6506825112a621640be81dd0425102e513887b07cb281c23143bf9be22adc30482b6825f2adc0978ab0859f16b42e941a181a20682113c6eb145a16bc404845c8443234449641a18882068a0ccc4a5135d05b65038b2482633b5c7588ec1024b1cbc40a4001956618d455d8001110622043d481988003049455986351576000424c8aa3037e0662000c63515762acc110813114ba00040b64131956a18d4559827b140e04c40d084f680031de446d800084432ad45598125156e287c5348499036e2a8a0ccc6d914ba281c4d983bf133505b655d840b026327dc3858abb14ba27dc3828ba6824b2acc31a8abb156a066436c8a5d140e26cc4cd870d04f604941df81bf0f061e0447e800102da0b3c51085f8824b281c55b887b1499000631a8abb14ba281c36c89b313360efc3c1878113ce06fc0928ab504f6278c15a8439044e149c4dc86370bf214cc29d84a3090e1c2c1678131102e000418e884d07d62ae42dd801d066608821dfcabb0cde0efc0b688dd137226fc16783e50bf11c3631a8abb14ba1de2205c7830e19002653d800883332acc31a8abb156a067c0cc8a610db2281c46288130815066655a8199033e2acc55c8ab5175a2adc17485ba8817102c59588d4828f2aec46881468bef22e42fb463595662ad40e78abf09a10a4631a82908227261c08945f7951217da268ca0709a12036406898d1361230666782c88b17279c167858a90933b5c2cb46398c721d023abc597109108d63a182350ead212618088c08b171ffc2c547e992d61fa44be45f79092260c2fb48d593ce1c32460c24f05552176725885d14cd1e5666781e88e4b3ac439244dd9cc21372399c7331da9182e3058ec68e5f2304397472591823b1a384ce511ccd1c1e72787248df7393c73346178c2e1c222b1c5630e1114d630b87068017002c38344858ac61c1a23ccf090df5029e78480a686033c2c37d424f9e16029a0fec4b90a6903860708ab88163093c55a40af816202ba033c067156d071e23c8aba806b0c0401a41bb837607f20b3c1c702cd11b62a5846c86a31e0c24242e985d20d42349c6930f29152e164854a80eb01d40cb48cf89be1c82459c30f07ae1bda28ccab1130e24e2147c519051d229e4c78af290ff0ad418a420985120822437c2b10629087e10f833a884310841758abc830f28840c343df9cae39643f8885d07bd1e566f88ab7162a1e52033c2c100cd21a66f38dfb10d1182625f8608843b34fc10e8d3c8047008c010834690bb039407388b290b703cc07a88b28fe3006400d83468f2b2c5c25f86148ef72ae471783d715d51dde50a89ff11a91d5621f89588e8b1dc435146c38dba38da30fc6c30c3e2d6238bc94513651b0e59488ce8a6b14d458146b9965a2172349cb15072d18566f286148d1f2ca44b7463d94ca26ca30ac87f114d16ee039819c8adf0bcc20087448a63189459044f1813a147c5c844e583a61602192cab7059a10ac1924479837a11e224dc5270ade170223fc8c514a511a622489b687db0d6c2008426878f34a42aa8b46872f189458b437d8aaa244a188c55515b90a8e298894082d718747218e4a81c3020c3f840df9bca21ba06dc0510b7502ce310863c815318345938af31be22adc2de80a9056d02660fa8610812f379c30a404185020932012cab701b6037c07080250d861a4c06f80e101b61b0c0208353105a2ae2020c44916ee11a2012c097004a010204bcab701b6037c07086c2808305b40b58ab716ee1ae45b58ab8804b2adc51680df004a2ac42d780b2804b2adc22a84e109e22ddc000802505462ad44a9827d08ca025c1034025956e115400080db01c2126c21f877b0eaa1e540208adb0e2e065c01284810621010607080db16ee126c21f8ab710861384277875515721dec3ca84f109b201043aa8ab901c2036c21f877700020e5c04c868f06fa0fb41e34397956a215c2324041872e112427284e109e22ad4470885b08ca0f3423f8040812f025c42b449b85ee126c22a800109ca2ad44a982dc91c329fc470477781be038443b45318eee14c21aac35515b117c60dd85f09363287452f4257956a095c58286668a47148c21748b39166189455b49af8592217c66849a7859a14942158ae0932f18ec59d8b26916b338445a498f83ea2c9a453cb17114e2c046fd419d833a065a150cab100960a820fec09b06aa07f2466cab9119a2d9a4c0c2690a9125de140824c806b069c01a495b956e0ccc20d832c929b231448f84d28f332ae407b857a841302743cc8b0904110b261648b3315562a143064283956a034c141824c928b142452e84fa90a7149c28e89d68a5306ac3b8852887272bcc0fa8b2680630e4c01888528ea7333c0f445bb809e1d4a17ecab705fa16ec0cb4861957614fc43048d98a3a06f446c46798fce19e2493c60d164d1a4610e8690919f34a42aa8d3116b107a60f48b3315562a1459d48b58b5233a4555885f19a22cea17dcab3199e18ec17d47498ac61d2213cc6170c321c1c42882788f4b1e9455b45d1919a174202bc0571571229e70b8ae490bb385c576471d9c2e1c7238ac85d0e2921fe42e8e008fdf1fbc38a486f8fde380201ec03d1a41))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c3b68545051a06aa045c09d0116000c3ec85710502225c10586ed02a500a655a851f0c8e00a4431817504f6074c55c850716d60d4c22a82331562191c01481d315722dac22a8453038e2acc0cf821284672adc17684bd0676011c1fc88f901da1b5c58f804d056601ec4de42139316191c5578a0710f6287c06387c309d627f4382895683a7147c01488630c8e2ac45598aaf12da18843be87d70c6605d40e982330052147c3238ab115662abc31081d30fae18cc1094233956e0bb425e833b00e223e42848b4f009a1392109caaf12da18843be807110f6142447884e283a72abc4b68ab10c421df432387d70c66296c0384029988e12945578ab118ba1e5430c8851049a1554694879f1a2a1ed45ac82f90ad63ab4721864703ba0adc4d587151566074c45b8b6b07ae3af42298455126639b410981dd156600a455842139c5e2e4c109843112fa1cb44d48af91c5e191c5b5845508a624cc73688b71d7a0f5c31285550ad63ab472187df081637746f9810114ce35547258af312862d043e8877b1da61fa20e9cab31562077455c8029955e25b432382ed0c42147c51086ff048e0dfc2848a5b0f122d3c53181d311e2232424f848d0b022bf44ae842d12fe2634238855d0dda08cc3bf8027005223e41da87d3067508ce22f89770e4e08cc1c2437f972a1bfc5108a07155e18844b6877d0c8e01c43e386330eca19ac0cd82690aba0a0437686e704aa0dfc46b858a8fd321241cd852b05551e7e558864715661e7c38f81c68f3f2abc3f38621157225b453786330efa01c238fc435140e288437f871f06a217e22bcc6ff144215e4204460988a6115424f84648bbb1774304899c801700f4005470191821c023c5c7530e011e1650f88b110051c7e36c8aaf140e1bfc1c689008d8328843be86ff08111a8e4b688b912b908be34783108047008c3f8822e86eb0dd452d88c50f16294a2b3ca890ace25e43514609944218220d9c1b30d811b762938a7f0611191e2688ab2897f390c1eb84bf0c4a1c7a30bc6f5128225ba168cdf31c8637742aa8d2915ba0b4472189a3043a2e6a126cd290aaa185a0ebcab503ae032c12642a184fa0a8225fcdf1156e1b7438f84bf0201040e55787e70b121b64503880d0c4225b453785dd02061df43c288388b3b2ac434d859d0c8d1c5e42987168e172ac434c870a8d87025c3614707955e18845cb45258b0e2aa438341038ffa2abc4b68b610a4a040a3ccc6d911551166557896d0c4e116444c44cd9be213322acc96d155d13062ac8b43053512ce260827f09651ce65598a070dfe2a7239acab3140e04722c4ca6b0b110dd631087e106e9047655987db023a06aa146c28d157118a676985968a8b2c2c55c428d906624d431440ad815a15146f3828c8e4714fc55a45c58b221712386c70d157511e676c84788b2f3b642cb43019dae0c02295ced70a551c867598ec08e3b3ac439a47078e3a1c1a26fc4df0e0d1c7e54d871e8dbb1c7438f45878e3a1c822a5c54b0b0d1a1636e8e388d072cb471c43bf8d0a0efa058c0b1156902be29b80ae8cef12d449143ed87da2ae21a3c541068d044e0898ab080132644004462b94121fa2296cab30c5614b2057c287015d07260d2885712a607222cfca250ced16264b98a030d0511462a784508a5b163429688ec871f25c439c436186c20e3a292c525155d08d676b8234844b16242cf82248bcb220c55c896d13ce176c3cc45bb8b762ae214bcab31572281c537829689bb2aec52a8a730ce10c3e18783d709b905f6165817c871b1f9c39142979572179414b825d0719181e04886068b8b16842e245258b1a1e7a0bec525156a153c0be42138d26084c30a47238eca16443914213842637ca4c1c59109890e6e756856b07350a861508ab092fb390c1eb87c88ef7390c3bd496f87ae2dba2e2c69b06721712017c2cd005d0a0e55a854305051c3e2a58d308d8f1c3c3634817902e2ac2482c94316c614e20bfc27b02fd1d7e516875e8c470a044824285850a2dea11cce4307ae08e2265c6230c42132a4a2c6230f8519e633c8ab28a731bd429c494187ae2b5a49ccce10c1904a6516812891f717cc47d492785ca2ac23d6cab1130e1eb2491ca2116211ec629387b091ab114c22a88d490c7006443148e18c7e117a0d0c1a11089235642b8465956a254c23244f784fa2dac2a7845308aa13dc413435d8d9e0d72434c2691419218e010877f15fe03b2138c271156905d613d81b702e9216e55a89530fb90d76382835c902f1a6c491481584f6170a3f1cab7059a201c196463584b618d2120cab7048206a2236cd15199e11b43f146018dd6202430047e38aaa2b723c0ce4b0fe2299a0aec35302b91de655a853f0fb90a8606782a08eaf34a42aa848313551c363c58862819b09fc1fa40b1836e033442b80b08e1717d424e40d581aa182e758860a8d5305dc51f460b8e6a182c092413f9a2a311c55785bd027e216c0ec8a3116a918de5578627155918d6130882287db295c354434781a60fb209fcd150b7a008c3f88347045e04fa304c10d0b4d13de4a982a08907338427b42b7988e120a09fc13f056d174e015842087270f0c1608572843b345410e839289c711dc271891f0fc62ae22ddcaa1035505f642b809d02f915be2aa8b5889ef2acc667863b124d13364348e368947) (ReplayFast.packedGroup 6 0x141c280859905d2145c42b8a0d1442098412d8635139e10f414580510096282c22e8197017a0a0408883a880af2ad4323834f0dba071c3758b231086151c55782cf00ae189c46e85a50946202c3fa87970549013602080290c8e013455b82ed0856022c1928911097a229414582c50582011c1998335156a216c0cf828502ce11541388a0d0dd606a4130863507b608a426185030876246c53f89d08117013402080c700522acc36e83530dd62adc215864705da2ad42a788b701b6288425784b9139e0a2c045845308aa122c2c08953141a012c0378261087a038c41185110d79022e55a8b4f0ece231404540db8c8e22dc2a786dd156e10ac06d845308aa0fbc17e40db969e1d9c462808a818f2acc0268aaf12da01040148647156a031c1b583691192215c506886901b6031c4648ab30052296c04540db81b62a4c2e680f681b72abc1b5864706d2215c4348a930b9a191c597842f04b609841b5836910ae23243758ab708560bb451080db08aa112426b858105fa012c145839d11f22cfc1998335045210ea06dc647156e281c1768aaf12da2d3c48d847b0a06178431a857b11f2056406d8623126d042e3498b17045e181468a8a771bb903de3238aaf140e12340518b4f056a055c23d40c795661bfc063864701ee12344358ab481ef191c07b849f0c8e010402684d3103e2acc014891b09ea14142938517156a1bac55b842b0c8e0bb45108a450516256c191832d14160144114863504e61d64333876902160a7a07bc041009a207c55a80290dd62acc506826104b603dc3238ab705da129c27a84a91516130c145895a81ef191c55a8ab705da114c22a895304a20a04143863511f2014434340c7956600a452d88c50117034453f8a0714422a4c529807b8f1a17e2022cab7008a2dc202bcaaf0b5a1bac53f81a0809b2acc43d8a0714990106559808b155e2ac431080290c8e2ad40cf8041156e0bb425e805701162abc5598029156a191c0208ab7097a0a14176819f15622034310896d0efa091c138804d06a622dc03d845308aa12040a980f71266207c0388a6311ce23d44ae89370fe6285414a857f0c6a1044411407b86a62abc4b686210efa281c55a87ab105e1f84063404d956600a40458041156e191c5578ab112da18843be8b9505da12f455a819f00f61154224815301ee01c43b881ab0a12061c1b288c9068625740268275167e27bc4ac41878c8e0654293818680f7191c5578ab5033e2adc138824712da18843be8b95097a0a14176880d140e2d3c25380710f8e12ac319870703361f94063891b0a0616ac41181db11f2132402885c7136a219c36788e311d622a202bcab90a0e0d4c36e81eb090201ec55c8ab50c8e114c55b845512660d4c28382ed097a011c5038ab109c2015c55880e501d2180202bc1df085a0f2c02b81b9127a285a0dcc1d906ba2ae45578ab5156218840e980f30d3211040dc89e70b1a1d520e9cab50c8e2ae445b81d283bf0d745578ab50c8e2ae445b83530a0e2ac431086cd081e074c40485f280f70c2440f807b15620394074860080f7084c216823315722adc142807b103a0e8c196863503bd08ce4e1804d04ea2a2a109cab90dba191c45b8ab1155e1bac4048a2111f507ae55c83530a0e191c55b82ed097a011c142819f094e166425484ab04e2208c56280e311f2106c206804d074a040a0efc41104e2208a0e9c1d9030e06aa0dccaaf0c4224dc262859b010a09a444d410390f2059c0ae40f78c8e11542298aaf048e2ac40818b9512da20345038ab50c4203a43198707033609a43f2845f010a18fc07b897f0992171c08486cf03d6162c2848b1c81ef2abc4b68ab1172a03a43838a070c4216744ae80f711c623945c641538c8e11542298a07155e20bc0a988e10c65031e3238ab7097a2abc55a819f05da129c255827112da0a14310835d118a162c4f3835712c621542cc88230afd01063238aaf156a067c558880d0c42262c43d8a1f102e01045038aaf0c42191c4b6877d08f61e142248b4e80832ae41a988b7018e114c22a86dd07421fdc020863f0e9e151c3cb8460818f2abc55886211316205c0638a1f10f6203455a87ab14fe0d741d0867d087e1fdc220896302da1e5c267408b955e2ac4310802901162ae42838353156606e40ef8647037211245588029156620240e941df89f6149c32384491562089c55b82ed10121bac5578a210dfe1a1c2468a8b0ad2014413a85f283a7034453f86eb155e281c51086ff0ad211042fc41b981162dac55c4153955e29fc1ba408b81160d944648647156200a45598227156e0bb4557896d0c421df440486eb02a6288437f848d0d0e25743e6805104ea11a20a9caaf12da18843be88090dd62d3c5038a2108ba168423d408b956200a44048aaf0c422acc4b6851f0f122e6436040298c8e147c014808b037213c40a941c9833e2d720a9c51f13e2216c0ef836908a61402045c029013a191c0e480290c8e022c0ee88a302a5072655c8b6b08a6115455a81c908c9054e04e851f156a09f4106815306d6215c506846503be115448d4153956a147c43584fb08aa077c57a408b956a00a455981dd1146296c5cc88c5155e25b43238a07172a0dfc5498a210c12118c1508b6b01160dac1a18857036221a44f385e50bb61162045c42b0a3e13e4571841f0116)) (q (ReplayFast.packedGroup 6 0x49e7168615020238b455c87c90df621740e64123967608ba081c1031565044e5b0838e816b1ea4447407f80fe0f9c05a41119562262c13541038b262e1207bc809022502d60a580b481df0f7455840e395620a8405d827d0b96228c1d4812701de23fa06ec7f508e5036672183d712c1035655880bb05420b72063c8b519c22acc667863b167622fa052cad702d61c22049c0bb09420c6c558406798ba333c59d80668103256c1fa406783ea2c9a026c0c7004a051c0268ab115662a4c03386470a7e06dc304851f0559019e5038a21004a29f4468843514ba0204529404d95661bfc3238025028e14fc0db809300ce21b416f8aaf0c421e643e280a515e20d84026845308aa127c06a8580809b1d8c5038aaf009a00940a386470db218844c3853f0eb604e44ae879102821e5c31e847081ab254c0194067955e0094310898714fa019a049c02505be051c323853f036e0d6c290834711b22abc01289870c42024a063c02515262ae445c8aaf12da2acc3f38296815b0a042f540a5955e2acc36c86ff1156281c1c68a21009a009455889870e16024c3b88b73150629d438b8471123e0d6c3c8409d93c21b4a049c025155e1c2c0128aaf0df21ce2040c7830bf1019e01286c714ba23443a08a530f0618c2026c7eb0b11010645d8025804a2aec3238093156e0bb40338041009a10ac27f8432809b2ad43238093156e010425e82ed008e019c21583a50ae2027414488a5066a10cc16280c7033e148c0db854f02ea03b428a8211015a065c0d483b30c6a254c019808109da0724183830b02760292020c02500820344559404180ce191c0638ab5069e39b40498ab71aaa311c380819907ae18946f980251c861294694885104f2269c59b871b1d7a01047178b9301aa34542aa87b515ba1a4c4be89a906422acc2418af31276299c3ef8e4b1682250c3bd8b4b0099035601280db1565010655a8ab3004a2aec0db864701262adc033842b018e0bb44628aaf12da269c13e809d048e173c2ba8a7901ba0f0c103820d01b20104145831f000628844e9876d13be15b43b885e10e0e24dc2508122818f2ae401287bf156a019c13e81b715662ae40128abb118a2abc4b68a5b00ce191c0498ab705da281c5868575142e0104440888301460ad42bb4041813a2adc2158040817b215c22140ad8c8e024c55b84bd05da011c0128abb155e23142e78807074a126a033c02500ce03445594067956a031c0498ab71be615546aa8c5d188e333c5578ab1109634a43878add094a1e5430c854b166e02b405e8e2f0d2625f40338e6d13521d2c17c88711c860f5c5c98ead05c20b542b58ab30c4a009455d863b0e3e1f7c68a8ddd078e16f4361877b0a72182a033c64701262adc25e82ed008e05d41e681b704f6019c20081030ae217a40bc863e815b2ac4559802501ee2abc558884b18ba311c25287950c32333c2a5874b1aaa2cdc17c809310e237cc559863b19c20f4458a80c7097e3ab40718e2f0d2625f41708ab707ae15ac31280251576390c69485550c2202b438f87df1c9608e468a8ddd061e0352071c0250f7e2acc0128abb14b62e645588aaf01262adc063862112da1df43ed88c51d5a212c62e8c47094a1e5430c8ccf0a961d2c6aa8b3705f221c46f9863b19c20f4458a84bf07ae18947218d290aaa184449d81110d721a0c4be8e4b04720b840718ab501262adc0638ab30c8e150c2e98a1b1565038e73689430ce21bfc510805709e61572063c02515721efc3238093156e031c25e8ab9156a0bb40128abb155e09ec0db88c501c502f60db827b0c8e024c55b84bd004a2aec5598ab105da231405e842d0aea0fe2088c63b19c22abc4258df3188e2d041df86691a29031e5588ab3004a2aec50386ff018e285a068cabb01a229fc50386ff1442285c2fc8a2311ba19ca081c093156e191c2a1842081ef2aec0688a7f0dfe28842d383e51102180a063cab914b62e64557862112da1df43ed864713de2e5403888810aba031c373858a81c715d41e440db94421bfc55d843514ba281c50b85f90f06206206cc09d08560e4a037c43100dd031e5578ab912da296c0cd8833119902f655786210c8e296c4b688c50efa20dc03887d70c6502b66678ce1155e2ac44258c5d188e1b0c5338ddd015a19e468a40a7905a021a011c023114d01be4d48a6700dd024e2058ab2809b1c843988479009a078a045cebd00ad01ee53c852e80df392c4a1805796963ab42b58130809b029c2cb8ead0e65009632380250a7e2ad2020c045074a15ca014ca0700f62012012c1bd0c8e01040268ab90a0e015c01480570082191c012845308aa216a014cab712220bb425e82c50582011c0ae816710b500965598057005201340208025009a015c020806e804b221432382f305ee0bc455c850712360bb40128ab90a0e246c3b986dd0c8e0ae40b38a1f0dd62ae41a98507155e05b4220855f108a000c207406f9572141c1a985010a2e16643238ab50fba067c0678271141a098404584a7096201bc25d408b95720d4c2838647095216ac037c0e3083a10340a180d90205015e014804d00822acc3758ab90dba0d4c3238ab5116e153c02b8ab705da10ac045845308aa160442b895300962834128806f006610f4130828706160c1c19a809281172adc215864705da2ad42a788b706a6) (q (ReplayFast.packedGroup 6 0x7142818513131106863238ab5005606840e282828343070c55986ff030e191c55a81b90ee225445578ab912da00ac0e2802503922ae429e80d312da296c3e586e3088e068408e41c9972a066a0e1c6470a7a2ad401581c5155e27cc0e0c8690b9900ae0c381b9005625440c38ab9046e009455781c10c8e14f455a80d3038a2abc2e6827d176107060e08a5b0f961cd20e0c647156a07140d281a706de25440c38ab90ab22acc0128aaf0ee22e540cd41b981ca03ca0d0c9eb0535066e55c853d0dc616ec28482e3107e02263d889888057191c55a8ab3033e2abc5588187004a2ae411b81dd034a069c1b7802b12da066c52d88bd060a1f2c3ed81c50112147c0dc8a2b14320684222809f12162e9443f8afa83732ac426080990585068655c88bd0d3a1fcc19483ed0ca2194c35d419b8c8e14f455a81a5034e071424f86c4805700ac559418783ba191c29e8ab5030e114c22a8932830f191c29e8b6a82c31dc40128aaf13ae05843e7414b81ce052a0bcc6fd0ba905de51089e707c905b609789aa82cb155468a8d5507ba2cdc62e816d0d2504f6250825681df04f433240b9856a021a037c001034a06c455d8ab903821a2c4628a5b0cde1efc0778ab3002e003c2058ab700de072c31283dd18ba19c47368d5502ca198c05c406f890e124c0374133942219ac41740ef826603ba037c1a505da2ae44628a5b002619c4559806f02cb3af45d48859140e2c6a099cab90afa04cc5ce406f800207041768ab9118a296c009867114fe0f7462e8ab11aaa198c0378ab302f239b4293862509322a5c05c886302ea059419d8b0f02ed02e668a85a903fe1c0c2aa8d290ac62cdc17c8ddd0fde2ae45ca8e431c5a338445a840b0f6a37cc56e81270c2a26a426f832100ae0b446678b3a80df3ab400081a515660bb400b81c11572231452d80130ce229fc0bc8e6d0aaa34a47168625001e097c68a84a7140e19042268ab118ba3af454b85a90cc608b46ee81ff1c8602e43818d550a9223f40e5840b166e128414088b51be621c431686ff0f6a0e5c3358add09be0734093810100dd05e60d281c10d15004e0d2800f002614fc28741778212281c4d6406b80d601a451a416d8ea6244a0b5cddd0c4a02e438d412383d2338431d812280eb070c03a4167836e206a0aecc490455038655c840301c1056604182670a1a07ba0a9cab9004a22e4557896d01e602fc0a986e281e72ae401288b9155e25b4078c0f101e616ea0a9c5270f1100160de80250ee206ac00281528297052c55741538692214c54a404d809a2ad20a8cab50a7e23520a1caf90285052e0748982817f02fc012412f99c204ba0a1c3010fa218a40a1409d92fa02720a3c90501b1050e12781e2813b0404721809c81af2ad4000c0d70002150c2688ab2827724ec3128a6681af04ec0008a33000204ec06b8ab91566288437f80c9080e0bac5af83f7036e27d414e892a81af035c4004141930e1884359413b9566102c55b4139839e0b4a071cab10b5e04444a3815081b70bfc15d40b5957238bc533861681331f6c204855d05021722000cab30276000404c86c714ba288406d86ff09a21b6450383e50a7e17e44418881037a06bc46e8783016a222c29380e309820d440a0853f000204e41b6857882832ae41488529013e1d94335892f0ab904ee55b840b1565036e06d8ab2813b049c073809c8273069c0d2886f10ad04c629f8ac1016e215a025c04b0e2104be5598ccf132d026604c84d11565042e4818ab1130e188417286310cb6232a07cc76503a903761b585b281ab1f6c2ae409d9c8638b455c87c90df61e0431740999576026422984550a7e127c0e28a4a81332aec04c853f039e1d7204ccab30db22ae45378a071366278c04e8131122e0ad4419856b000228845ca8ead0dfe2aec06e81cf1a5218ec31282ed025e22e430e8e2d1bba02e429f8d551cda338428f886b06d20dac1db839f10ae0b9c47e80d504460a0413e83030d4e10243358c5d189206d449485e309aa22d43c580c70c261b6c6f98ccf10a2187c56e884d0e3604043028099021606a42c38a67168210c456b86f51352250c397872502721aa475e40dd825e2ae453786d9140e204c00086cb0c56167c37f88b90dd6245c51080dd106626cc4ee89db06e20ca41cc895d0af6178c07c409d95662adc04e8abb0a7e073c435836906d6215c47e827d156216bc140812f0772147c48d86ff144e079c105409d956604bc55b8ab9157600041138ab1017628b42fb86d9013a29bc1af81ab072a09f412f871907b104be0978abb06a614fc435412f95662aec29f812f034e06941a1886a825f000437f8e2d157204bc31282ed1c8604c46ee80b9157614fc6aa8e6d14423ab45ca8a0714de1b642b589b306be278c09d8d29039e038c28f88fd050209f4335857918ba07343d781b50f16203c59b87ef172610c426a8df30c0a2c5c3e489a90e5e031c56e810114ce392c4a1872506020aac12786290fa23af425a82cd138a11bc22e81770fd904ee36c8a071142000429f85dd15822ac2097cab3156e2aec29f8001039e21ac1b4836b10ae23f4140827d1562262c43d86ff144e04bc250825f088504c6559813115722aec0e786d90a7e1d740398b4508a6115442b824b0b06260444686a482731d0c11a413194ee2aca07cc0f90bb1) (ReplayFast.packedGroup 6 0x27bc4f989e7115e1b9c41980d4818721ec0ae402f8856146c25a815d110a0714017817b0c0d00ae166851b116e2ddc2248a0714b612d40ae8885038a21ec4f789f302f6256c259802b035e07144628b7701ca03cc49485d704be1aac41882b507ba0aa40c180bc805700ac1b482bf05520ad40b18af70356000c30388150b862ac414080f8805706bc5038a5b10ae204425584a9153205fc1a08ab10056030c07c882e830700a40a0417b9446139a0aecab3140e285a0a7c1c50266009455f413394b607140158abe81332acc0e28ab105da11245bb89c5017202640cf84b7154a296c084817b149600ac012409985da2acc4e280b9139627344e381c515622ddc373851d010e20b43ff8133106620b40e288c5130e02640188987118a23a44ae4099924217d42fd87b7013104ce012825f028200a4088c0a1017902e61b480b9058d03be55c88c5062a0ad452d808713ba1dc43de8156814300a403b80a109b617c2050c029038a097c5bb8549034e02841b581c5002a060c1008500814301dc00a81c5000213bc26c818303ee2552014c0311572231455884a1032603bc0e28b770486074c52581b105da031406085810062128455c88c515622acc140866b144200a440884b502e612b449889a50bf227f40da87a1029d00a65bb80c5018216041218a2101de07140e98a4b199e18942508ab30002355475e8ab905020a6c558866b039a06c468a8c5d0b5207fc45a8263166e1d24091871519c22cec01888c51c5a39b40c58ead0266296c503856b1bba2e6423d86150222233c6f9843102021cb453380a513522be40148ab10d4e338462e8e4b0dea390c5a08987026e0572014c9430fa23b4c314852b02ee00a40f185d1078e0e6c5238b410dee028437989871c85064e4988ab681df1bfc55940a19562296c018807b038a02844ee89db14b623141e9847f032603ba0e9cab30dfe2ac45598281144219ac1f28ab3018a03045038ab914b601ec25088c5002e269418a82b5010e22bc0ab89db13ba17b449e896b0c8a1992099c8c512d21f54099414184ae23f40d285828057261c557862102820cf40158058830b12ac20840bd956a097c05e4107956618ec667824910be3384091822f18be224430640238202008a017cab7096a00ba07ec1070d4203f202cc1851575007e00c801f004201620e4c0311569068655b84bd0929066e176884c83232ae452d87ca831718ec559414f8bda175c0a7865f127a1e1a03dca2b00f506264688aba830b23443314181883610a203ac58306aa01d208ec2370a91008e68a802281e303c455c8ab30af62494503811c81ef2ac431080f6825b2ae4557896d11722acc3b285cd04da1f943678b610f22089426481a31132176c096857b03c20ca2056c5cd04d207040568254826f1eb45a840e789421522070c40b1565030e14088fc8113128412940618d620ce41974031806207243cd8a33156e289c43d89f48047299c011813a8063072400081c504be032404480c315720d6c28384030c1e020c2c783bb01c2018401840c38392030c5198ab681c7281c11640c3956615040e2836501860b8c09b819b156206040738b6b06e62e6446281ab1316038a061c1c908a6030c42b8404826f066c55881370b5e039c3cd8a27069906060e485df0f36039c0cd8ab10cd62aca073c1c9019215040944089839203240cd8ab10a82061455b898b025202240cd8ab1030a2adc2d180e901ce07240c085b8830b28cc0e441818c9e101411b85cc826f1b440e44089956615040e480c9011204a614083e8811304dc0c481c90342066c558808903122ae40c88365026e1dc40e481c503362ac42a087db0ec204a455c896d156218840c08ab90a12296c23b41818316060432a8643160e01443a3873f0532274a044c1d3011206ac3708a33156e16bc3af4089957225b41b28771038a150407a8089039207140cd8ab10a8204a2044c57b031606142848a5b01122d3a094c94d12a2231c46188d3034628cc3738129156d074e32e86610d7504de0c8819b15621a640e4813714662ada0c8c19b1562064451981c88323262c55b41379562188409b4189839200040e2825f03362ac4521860f02121fec55b898b0b5e074c0e487fb156e28b40cd8ab10b5e262c45b883d16a61a5c0c4878f147a06420e9c1cf0c42053a0e7c7710fb606ac370869083972ac434c85f5088907265598a070056285a0cdc3650335070e55980bf140e16c20cdc1c501a615040cd827d1761066e0e981cf0386191c01281c91172072c0dc8aaf12da071412e85b10ee2066a0e9c6ff1565073e5038ab28337066c52d86e283970d3c32341c98c8e0d3c55c41c38f36108c17a83c083431c6420241878dd21eea0a9c51d152100ae1b2802a82971b8c2dd850905de1be2055c0e50c0100ae01580ab0c8e2ad421281dc8057077432384a9005614f455a8885095e1e8c009844908a618fc01586470a7a2ad40e285490c8e14f401286f1155e061c4f689f304d209740a940ab8056191c29e8ab5110a052c0ee80ab0342096c4cf83ff07f906860e2853d04b209bc1ff83fd158a16ac0f2414b8a06068401581871572191c29e8ab5038a2abc28981c314b6140422984550c7e25b42a48ab9004a22f455783050f96191c1348ab303922acc0a58ab0839327b42a941c3956a)))) (q (q (ReplayFast.packedGroup 6 0x215c28281dd0a920b3425a82ed094e15444ad84a910c9008e55a81930a7e0714012802308aa114c24f8a4a8047064c012802307ba2ac2011c193156a14fc0ae81dd05da18940e2809b0a06009420b8ab30dfe281c26a8023097a067c0bf8271036623f2011c1c91566224c01281931572077450386ff09aa37cc0b58ddd172a38b42b58ebd00ba3454667824903fe3ab40c58d551c8639b4670885f04c62cdc3028b17038610c439680231d7a15ac0c98ead039239b45598893004a077450386ff09aa37cc0b58ddd1aaa017468a8ccf049207fc42f8263166e181458b81c308621cb45ca8e43015607343e489a90232250c7258a67020204c41ee8c5c804734a40d183dd024e31744d48b3b004604620e8c509108226b20e7c343013d02960528941157103d607a86d5039d04c60988ab2805b006c01680288047390c0118e4b14a208744a183df0b79008e68a822f004501f655b82af083201f20e3c615119d070e26f8aa9119d06ee7178ab907ae233a0d1cd2906f90656667893883271344559412190f6289c1f28ab281fb03f409041919566333c124885f0c763384306868f0ead00a655b82ed0051061e2df8024829f0094323814f037a12f41768ab513e21f0c55f84a1155e0c0c3518ab10f720a3c31a418383922abc4b686ee82ff14dc2638284827f25c45c540d7809a04fa00bc0d7002d05ee08885e68283050455a416782ce2ad2055c0e9015505de0db8aa2812703240494173966a1822003c00708a1058e003833e813f071404f415f8892001c430415d800e1d9a0a7c1bd000e19d20a1c00112a904ee09d84cc8273000423a41338e9221c2098cccf02450006000804c81af035c026412b809a345462384a503fd04660038142822329fc55d410f800e04e203dc07b157502ce0598aba81f3088455d400980122aea07bc007038d03ce003819481df234455d40e5800e113a071c0070e79037600384d281ab158455d40c3800e04aa05cc00706f1029e00382768143001c3d3409f800e1aba04dc007123502662338aba811b001c1a54085800e13f2034c8db1575014646e8aba80931e3455d4031800e1b12015c8c51575009e52c8aba800f001c3234017956e18946f98ddd0aaa2b740808a671a2a0f1c1688b410c3a2d5a003cab516ee001c55880490056005c55c8027118a2abc0c88007156215640dc81c504fa2ddc55984a1112a2ec411b87db0b9a1924078402b802e2ae40138a5b118a2abc0c880071562156401881c516ee2acc028802b004e00c400b8ab9000e2ac45bb88c50ab225744c28aaf1566091c11b8aaf15662ae401886090de2288445d8a07025a052a028c86901c622b42c8808d023219b42ed86b70d6a237c48c895d021e057c4c281a30ede029a024c025010e25d445181dc804f001c55883dc802f07740038b7709ee2ac200ac9870c421c2c55987db0de21bfc45585b70d9e232c0bb4007800e00c40128987155e18840248007002e077401280150a3e00ac4c38a7d155e18840e28b7716d6209c0a880270e16038402881d9042e02fc2f5869b07c2027c2224051930e1884385805105da20fc48e849d0b6e1a8433b84ed0051014644f89df13c2278c3b88137003a000c07b899280931a8c55c4029867623e200bc0150092032c28f802b000e00944c38a7d155e18840e2870b0de202fc2f5869b05021114103891d1442273a00ac02b000e009453e88d1155e071455980150376026c1b58ab903222e942f8896d1212021444f89e10e0d00560038b77005600c4012898714fa2abc3108017038a2acc0128987155e1884229815110ae1c2c22f89770bd602fc3b886e1162227440e1874d0029005e5b586a31571005648e864c800f2ddc003845308aa160c04380bc800f001c0288b7704be001c34a801503ba071400b8129082e15241f48ab3046e00a2028c08716ee02f2014ca2110ae0da40d3858101f2069417681c516ee01ec2cc80ef070a01442d7827f04de208c24b88f8802f2ddc5b5400796ee2dac04c851f1572231402e80bb0182031420b825f038a2ddc1b482f1057a166452d81dd05522afc55982b500522e6444e807b11fa07f44ed89dd046e001c001866b002e15c4404820f00d2170200bc0030cd615c43fc81f306e22082003c23713ba276c4f0807b03ba0aa415a82c505e2005c55c88c5035603bc0ab896b12ca0dc436f8007070a208c24b8244813302ec12f81c516ee2afc0c1408781820372015cb77089206f40158773157100ae0158ab480bb035c026402b82ba00ac43d8ab680572acc02e802b004a097c28d84b502ba22140e28b77010e02ec08e887b0656011402881870c0d021e0ae89f313de2ac402e802b004a097c45b8b77038a021c0ae888113e627bc4418ab100ba00ac012825f116e2ddc5038a5b038a2314014814105520ad444e89c100f602644ed89dd14a61e4c1b88576810f04a41f4854901f202840d281a700f603bc176844915620e142ae80510b5e1b9c4e287750172065c0e884b505da2ac40438a07105a20bc55a87ff10ae05cc3d2405d805600944cc814f156100be0018765035209b4084805c80572ddc503815d038a22dc015802f01ca03cc12f883104be296c0e28b7713ce22bc0d882b5055204c42c18111028100be061802f156204cc01580c3005e2ac45038a5b02ba) (ReplayFast.packedGroup 6 0x98c6aa8b370a6a1c4c3f780f71c5a071c2188ebd0ad61cb430a855503ba189467088b91562261c6f9810114ce2574052896512d626a408c82a316822bcc0088d2900cd004e1818aae8023008c0028ab1130e1bac2ff8a890b3e20ec0b7849c8017001455880230392002c0c98ab5038a2afa005c303155d00160c98023000a002c008818313322ad2008c0050326008c48883bd076e2ad43bc80cf0196027a005c19301ee2ae2002c013032607741768ab5038a2a4c017800b03b200f424b801103720184547828b000a2acc55781c91572091c02081b9140e28840118a890b3e04b43a2400582a6001201ec02f0026002c00d81d9156a07140c9853f15262884557802300e2070401e802f0046004c5578ab5038a064c29f8a93038201c45598a0714422a240b080f7037100f613e803d01ee06e201ec05f035500be0c98ab50046004c0c18ab902e6064c29f815c802314fc0d281a7093e058a005cab5038a2a4c00981dd155e008c03c86f100160cc419d81b500c2141c008852715120242008c0bf14722acc02e85cd04d200ba005c013155e008c03c86f10c362ad40c9853f000a123424b800b107e01140d5815d0371002e0c98ab50a7e0724011848d0eb6125c003800d1bba37cc080805d1a2a3384005803d0026311c0cc82630e260774312871b0096317c309818b0d1e15bc06f86b900221bc475e81c5152615ac5578e6d082a34a466781c10bde2d0434280a513520c84396808512da028c05c814a810b3af40e48e6d1c5e0a8c756811880c30724549801314422abc0118ab9008201840748ab3140e1f6c123812d115626143678b610d45011655a81c5032614fc549801303822aba002c01303262ad400281930a7e07145498aaf038205cc0d281a70061001600280f70371001655a80230026064c0ee82ed151e0a2c20a827d0de22884022800480f32ad40c9853f089201c40d281a7014d01c6009807903722ae40ee8193156a2acc25a8449038a14fc54982ed155e008c0e08b9500c201c4547850908d6021203cc19302be2ad202fc83f0009012e0258ab901ee064a025c013155e008c0e483028027064c1ee40118a4a06ea007c0a51351001e5598ab5000e2ae407b8192800f003c0038ab10046012c00887b300262c4a025c007156209f466781930a7e317c0e4805d1a2a2adc6aa83dd0246067c0eb8151029d003e0038c5f00ba345466781e903463552003c193000e017468a8621156a355455781c50a7e0224083400783260174003805f156a062c0e2853f04be003c0498c5d00f2072402e8ab30046094c67089870bfe127462e88b9023a333c09486a30b3e2574624896512d6155c225816f0acd004e0e281930a7e077402580b70b02026c28182ed0046037407280af096a02341cf885700260fc409a409380be2ad40c9853f0c82069c0d281c5093e00c2007c05f156a07140074079999e07a468a8d290aaa05dc3da816c801f2ae40418353001d01de55b8df3024d017e0038c470326017468a81bd156a062c29f82fb1aaa1f0c0ca822e800f048400340118326008c5898449037a060c39180e31571003e0c980231572207428383ab01e5001e007800701762ad2003c00f156a311c557811f156e35540c982ed004607244c3805d1a2a062c0678ccf05f6068c117860d19c210cc351828b1572001c20a400f9aaa017462e800f155e311c425846c801f2ad462e8d55032614fc12f805d1a2a27c4098400d956a2acc5088077001a003c38c81a700bd003e55a8011001e0714525853f0325003603b8ab5156628440e2802303922abc32389710b2a14fc0d3800d0eb601e4367845710d2249a03cc00d156a024c011400d80ee2ad432381a70a7e2abc05081c900462ad403b800f155e20ac00681dd086e06b45b0890309d201e2050cab30b2a284455a81c500461b3c2a68457026e128422f40798c8e069c557897105ca25742468ab1085a0fec193830d11e501de03b864702aa01e403b8647156a05540d2823701ea14fc5578ab31422071401186cf122a040c07881b90142114c0e58ab5034a14fc0e2895304fa199a078c293035501e624f8ab50c8e069411b853f038a02840e48023054e2ae455a86470a7e1d6c557882b16c225c45598a11027e252c12386370bb626144bd87e501e2132403c8ac682ab03d455a80770c8e14fc5598aaf0b2a28440e2802302aa1b3c22b845f094204da0aacab500ee191c29f802310562acc557859512e228440e28b6102ae11242c081af0f6e05e42ea8565015a2ac41b3886909220554296873a82af01dc0118ab50127191c29f875b155e20ac5b081c502ba024a09bcab30b2a115c149826910d209545588281130e04da07ac07715662abc2ca87610daa0b62049cab903922d3c16b8737120e176c4af4077956a01dc29f819280ef064c0d98ab9106a25a401188b9156a07140498077104216045a74093836603d455a8ab912d2008c45c8873012503d655a81c51566284412f81b3157220d40e68969004622e4129854907d20474140882903f22ac433581cf05ae055c07a838a839f069455c83430f11073602e81d103dd06ce07b819282ff2ac44c3870a8157147c55a80ab11f9049e6ee85308157021c0d281a7039d008e0128ab504be07140c9853f0046112406e80e50186026c48f836b0282)) (q (ReplayFast.packedGroup 6 0xac060848700fa0faa007c003199e2adc6f9816b1aaa2ad40008d1507ba31742d481ff0e062cdc09381c3005239b475684311a52014c0c58ce1116a068c3da86e5014a26a459d8017010e1f8c624856b00062adc0148e6d1be6355455a80011a2a0f7462e85a903fe1c0c59b8127116a068c37280a5135234a43da8ce102d6070c756843103162acc6678b3b002e00ca002c0031be62adc6aa8ab5000234541ee8c5d0b5207fc3818b37024e00a47368d2902ea0f8c09880c71d5a1b9400780030036338455b80291cda37cc0b58d55156a000468a83dd18ba16a40ff8703166e049c0e18431156234a42aa81b703162acc667812f16762bcc00b8b410e4a021c02e8363000a1c741408e430cd61bcc21c403380061c940148e6d07ba317455886251bba2ad400085551a2a062c6aa805d000a2e5438e8e43029a0992015c1b704f603b2014c003156a06dc064868b080e036a009c085002500960018885056a221c42640238006104c59887c0802b27cc4f689ef136606340b4855c801b064c299800c802700f4034400d8006064c55c825f0309002e4d480d9010d00260018ab90106104c3408062800f2adc00c80430051000e55a80031562001c323834f004a01540028ab9002200fa003cd55009a34540958c47001206641318b3719c2062c0038ebd004a39b40018c5f001a0014557805f0de21be40288df302660c442fe8e2f0d26184c0dd800b144200940188005007e022c00380610dd600ac423883b021a26842fc400b878e04ec05289a90642002c510802500622abc50286c90476044a005cb410546015a004cab300f2002c5578025071e017c0288e2f1cda00243128d55199e004c6f98ddd0202299c0268d150256311c164874904c62cdc38a8077037602944d48321000e3af402b82a31682062c0018c5f000a0f1c37886f9047d002e00484cb155d00260128aaf00be2ada003c00700f22aca003c025155e017c005802500a22abc02f8df3156e18940268d150256121400a8ddd1aaa0b6c38d8e2f0e062cdc03b81bb001a155456e810114ce029473689a90642000c5588647156a1a2455c8ccf04fa34a40c5808b037e15ac67080071d5a1c9402e871d001205142e14015804a2abc0458031071e1b240828a6c802700342aa8adc8017000c1928ab08013000c62f804d1a2a311c45940079cda062c623860d001a2b740018c5f1562013468a8b2715e604ec15180d70151000e55a86470006150c5578025130e1884018883712ce016400a85090026156c4878071000a001c03d80670a6614ec5828023036e002c0268a21090e1264249892d0c720b7c44089f313da2acc23888ab02121b3c0ad85f9035e002413e80330d3a196432b80ea806700cc0268aaf04d2116c51a805b023e046c10d821f064d00ce1c3808f06260ac419c82290eee07c40f686df047a0e0c1bb8033111216d435f4009804a000c51086470a86261c5578031121e27cc4f6862100b22acc038807b106e259c00a847111561b3c2fc85fb088a1a6c0044005800a0e9a045c005030d01660028058811300140bd4087800a022a037c00500dd0216002811080f7001403d4079800a034202bc00500ad01c600284dc80d300143394067800a02ca030c0050e19017e00280f880bb00140924055800a03ba029c0050461014600288f6809f0014586404b800a2092024c0050f7d0116002882480830014486403f800a19c201ec005013100ee0028068806300140c4402f800a0142015c0050091009e002802a802b00140134011800a26ea003c0050ce5000e0028025155e03540098647000e05f45578621000a013400881dd0016004c0038647096a2acc37f8a07036e00945578009000609742e280ad0eca09a40d3848904da0c4c0848015007e00ea00aca3500aa085c10c857100a62cc4120840101f1002600a80050dfe281c012800914420e9c557883f13be27640c4898700b21b9c26e80270bf217ec46589210d3e1fcc0c784710eed005637f8025155e05fc39a4011800a001c55986ff140e28840db8025074e191c55787d7128a097400a8011041100560bf87350ee220fc4ec86e70ea21d3c28c85f8800f00140db8025074e191c55786f9007a00c40cf8945000e00bc00a403d800a00941d386f9155e06dc323803d033e2514003802f002900f60028025155e013468a812b090a0044381800d0aaa2d6417c8ddd0fde2acc75680231c5e004c3238c4703ba06443128615012e1b0c0dd80a505c200f40778621130e102c2ad8b41016a1bd404581471cda02c40698359084d00f60028025074e1be400a8aae8063013400885551a523454623848315e63552017c1b504f6191c0cf8ab3036e002c0088647004a0b7c2058ac3009e047c08a848f07e60cea005c64700160092011c00511ee0092009c005157200944ca89bb074e19c2008c00501a22aca006c005009a34546238ab305f61ed40688d2880172214176884e800f2acc55786f10dfe02b405f40058326001407b8ab8800b07240028ab10046004c0c98ab50a7e07140ee82ed0046105c055826f04fe001c55a808704be064c29f81c50942039c05e81a5034e114c0184007800e112425a82cd021e030c1d8882301c20cb2003c0e103263ab40e48e6d000e008c30e800d1bba017468a800518ba16a40ff800b116a) (q (ReplayFast.packedGroup 5 0x468a8005004e064c1ee8c5d0b5207fc24287031aaa2cdc17c8ab11572020c018807307ae25447368e2f1c8625244a7802f110a06dc12f887b10e6279c55b887100ee06c45c9841312fa3ab417089a9001622d40d186e501b2021c165858310ae065c12b868d006e03f2005c003156a01cc12f89f1033a126417440058326000c0078ab9000a21ec55b84b50016014455a80011a2a0f7462e85a903fe355425e88b5026638b41318df319c234a40b281c31d5a1ed40d18b37036e062c43984971bba1a2c04e8e6d13520b840438017199e2cea005c003000a21ec55b83dd00162ac2007c19300062ad412f8001036e142c0418005110a124c43d8873092e11f455b88fd0972104c208826f0e52208c15a8023156607bc42085091335002e0428a21097a12d437580ff02e2004a002c87b0009001e00180c5006900160018885156a00040db825f10e600140418007042e01b403585850a12064c0018ab5000206dc12f808303e604240ac80730a16104c55b800b04de09fc411800f006e065c16282b10101003e001841306260c5c25682b51359002e55a81b7008a1daa003c003156a0014039825f000206dc28588730826020c55b8df302d6221468a8d551d5a003c19d819307ba00a462e8e6d199e16a40f481ff04c62cdc0038003110a21cc002800f03260f745588ab504be2adc5598029067600040db850b0826020c2ba80110016000c12f8ab715660cec00081b70a16104c0418885042a008c25484ab03020e940d48025033619ec1c4867e801707bc0ac884107120dec18e884d063206a4160801d0796256c4f188650c9604f4477895c800f38bc0068127037610c400a8215004612a40c083a5065a06a416682c5007200b40d08007032e03ec09881b10dca0294441810b00150056001825f156e2acc19d88850002020c20981b703de210428480150072009433d8312802b000c00081b704be020c0f9800d0a16104c55b81a9159a0b041d282b30d5a0d141d7895b075a00dc432893f06a9003e55a8ab7001e000c00081b704be007c284804a801f064c0018ab5000206dc12f801f0a120f54209800f0bd20054293803e802b000c00084ed0292086404a807f036e056409c80210032097c28584130efe1704032827f00ea00dc395400f8006000427681490432025403f81b702b2097c00f80210032142c2098575071203342e04005800621cc55b8885156a06dc55c8e2d0aea00440248053009e064c1ee89f313de2ac4002800f066e0cc419d879d0ae200ac0da81390efe025408486ed0416157408b8014801f000c55a806f157201242ba8e2d04be003c023816713e2) (ReplayFast.packedGroup 3 0x45598a07142d0006001800b010a2ad40028027157201cc0c9802f0076010400081b704be104c0078ab7001a21d42b2803d03621a040048bb3000e065a006c003001e2adc55a8005004e003455c84130016097c00081b70a16020c0c980310082221400880130016142444180888027007c031806d02860e445d78141042a0f3c29d872a8023000c12f8001036e142c041826f04fe07ec102820303de0f141e7838107e9003e001800b010a2ad400280271572020c0c9802f007601040db825f10fa21dc01e81b10d0200240a1858303f6095a005c003156a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a4080000000400800000000000000000100080200000a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a4080000000400800000000000000000100080200000a0100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080000000400800000000000000000100080200000a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 77, 87, 100, 175, 186, 219, 226, 229, 231, 235, 250] 0x40008a4080000000400800000000000000000100080200000a0100000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
