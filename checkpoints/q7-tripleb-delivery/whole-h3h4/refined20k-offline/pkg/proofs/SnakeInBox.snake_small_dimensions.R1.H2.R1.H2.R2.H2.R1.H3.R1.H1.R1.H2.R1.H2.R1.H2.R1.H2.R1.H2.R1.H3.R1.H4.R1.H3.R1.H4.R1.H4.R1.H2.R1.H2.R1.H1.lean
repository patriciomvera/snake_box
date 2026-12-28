import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b61742d84b) (leaf 0x120810))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1d432825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1c22844e891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da374688cd)) (.fork (leaf 0xbe16c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21d432835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622b448831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d21e434865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8d6a236)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e2744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0xe61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1dc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d452895) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11e80c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b232463889)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13225c4a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437831) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde19c17827)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234467891)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629451883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da39452865)) (.fork (leaf 0x19224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c668cb)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10aa13) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0xd618c2582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a473869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xbdd742e6)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0xba1542681d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba15426845)) (.fork (leaf 0x1622bc56831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba15422815) (leaf 0xb4d62234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6584f)) (.fork (leaf 0xd619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x102a03) (leaf 0x13583a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625449883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11f80e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b616c2581b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x114a27)) (.fork (leaf 0x13e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023f47a8bd)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394628a5)) (.fork (leaf 0x18624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3746684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xea1942a835) (leaf 0x133836))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b23544a855)) (.fork (leaf 0xde1b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722c454889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x125643484))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbbd702de)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1742d81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635469853)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe619431843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x112a23)) (.fork (leaf 0x17e27c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45a899) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc357f2fc)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232462889)) (.fork (leaf 0xc21742d855) (leaf 0xced96242))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219c23827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc60881)) (.fork (leaf 0x1c62cc51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc6d8d3)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be344678c7)) (.fork (leaf 0xd619c32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc52895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c69857)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239464869)) (.fork (leaf 0x11518f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3346588d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1622bc48831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x72064)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb6d66234)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1d432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f841) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5989b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758723e)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c5786f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c45788f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x110a1f)) (.fork (leaf 0x1822844e821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x18622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762cc5589b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3446688d)) (.fork (leaf 0x1be17c2d81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744d88d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d21a432829) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb9d6c236)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63dc79873)) (.fork (leaf 0x17627c4e89b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0x101147) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1de3446788f)) (.fork (leaf 0xd619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde13c1780f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc2d7e23c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232462889)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x15e29c4782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233464851)) (.fork (leaf 0xde1a433827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15629c51883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ca31452865)) (.fork (leaf 0x19226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc6a8d3)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842c821) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d459895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c54869)) (.fork (leaf 0x11218f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a32c6288d)) (.fork (leaf 0xc217c2d84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1942a845)) (.fork (leaf 0x1822c457891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69853)) (.fork (leaf 0xd219c32849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb5d64234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe61ac31823) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x13a2644a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc658523e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19231c62889)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1941a825)) (.fork (leaf 0x17e2bc5588f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c66851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1141a1) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239452865)) (.fork (leaf 0x13224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1de39c678c7)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1b23542c855)) (.fork (leaf 0x1e62d4598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462855)) (.fork (leaf 0xda1ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbcd722e2)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xc21742a84d) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622bc56891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11a804)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c6384f)) (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e434839) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1da1b435865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xea1541a815)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x1a22c448889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc4581300)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d234464889)) (.fork (leaf 0xc21742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023f460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xce19431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4781f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14224447889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc0d7a2f2)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xbe16c2b81f) (leaf 0x124818))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23746689d)) (.fork (leaf 0x1ea1d439835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c456891) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1111d3)) (.fork (leaf 0xf21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x79072)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb7d68236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d436865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce38c51863)) (.fork (leaf 0x20220438841) (leaf 0x114621440))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2ec5583b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc7d8830e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b61742d81b) (leaf 0x120890))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5388f) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x10f1fb)) (.fork (leaf 0x14227448821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x14622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744d895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d21a432849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13e2744d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xce18c23827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb155b2b4)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be3446784f)) (.fork (leaf 0xd619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc33837) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2944a835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c69857)) (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14224446889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11e88c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d232463889)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1422644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c434851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1a433847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023fc778bf)) (.fork (leaf 0x16629451883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea394628a5)) (.fork (leaf 0x15226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1be36c678cb)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842e821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec59893) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11d80a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba334658c5)) (.fork (leaf 0xc217c2d857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d81b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda19426845)) (.fork (leaf 0x1622bc54831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x5702e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb5563234)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822844f89d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43683d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3345686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11f88e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c63847)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x15a29416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1101a1) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239462865)) (.fork (leaf 0x18628c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762ac4d83b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1da3344684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d459833) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1ac3184b) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbc5712e0)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1722d41c835)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2744688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb355f2bc)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe619431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668ad)) (.fork (leaf 0x1a228448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc3d802fe)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b234464889)) (.fork (leaf 0xc21742d84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63d479873)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023f470881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d239c728e3)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xe619c32863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d452895) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d239454869)) (.fork (leaf 0x12223c46889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc05792f0)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe17c2d857) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746a89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba16c2684b)) (.fork (leaf 0x1622b454831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1d21c434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7506a)) (.fork (leaf 0x15229c52889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2744680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11b806)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e841) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc758730c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b616c2984b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de33c5786f)) (.fork (leaf 0x10f195) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c2344678cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1c22844e821) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394668c5)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da374668c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1b435863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a452889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1de3446784f)) (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0xee19c2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x10f1ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc357f23c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232462889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1922a444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2844f897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d4598a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45582b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11318f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbf57723a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da374668cb)) (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1cc32835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c457891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb6565234)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea19431845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec598ab) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10f1ed)) (.fork (leaf 0x1aa2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc6d8623e)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 6 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232463889)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121812))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14e29451883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe17c2781f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238440861)) (.fork (leaf 0x1e62d459893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac3184b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbd5732e4)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x123896))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20230440841)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb4561234)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6588f)) (.fork (leaf 0xd619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b45582d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3945686d)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc4d82302)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0xba16c2a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de37c688cf)) (.fork (leaf 0xce19431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xda17426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1101e9)) (.fork (leaf 0x16224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc157b2f4)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c456831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235469895)) (.fork (leaf 0xf21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e2444788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1b432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x20220430841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xc8589310)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfe4a48933081d0abe55b87bb055d0dce55883710d421a9c0b8817510561f8c427437195621bcc5bd86f086d3122c59a848c866727cc1998b5509a90d8e43c8b9110ed0d863d58334866727cc199435d85522ada1adcb750d4605c41acc8230fce213a1a4c30104dd0d0e1528ab686831f043ca433f916e05c219cc1bf0add0cde230846704de2af219ac9330c621922199c45909b10cc60ba82fd0ffa21fa03cc487091e01e425a8172865f2acc0b4850504810cb60bd874d0d421a6a195ca55146d0ca655a815d04fd0c9e55986b70e390abe10b82ae864b0fac1f381728647079c559431d94e629344f88a8a861721ec5c6887e860b2af451e8b9914710c064bc897b02e10bf6445888502e90be647982f885f70e641cd816e85f323dc0ba42f7870a0e040b74257868a095a17acf7b1f1509161228dbe85e709146de42f1848a36ea177c2451b710bb61228db683a7074c66b42eb83a6335216cc1d319a50b360e98cd08597074c6674235846a3322162c235198d0b0e11a8cc4854708d466142a1846a330211cc23919550a7e11c8ca8853b08e4653429b8472329214cc23919450a5e0058c9a8487090c623429584863112149c24318850a461218c4081b7036c612423d847a3052147c23d182508fe11f8c06842308fc60241d997ee07641088be8851b07645f2427195561812032caad00c909be5328809135d09b605482698892043a133c8a1115210f42054257883e103212ac63d14fe1e72126c39102dd092e35a872484931ca435386f8848f37444058dd2848b36cc0008db48483078c559402d821e00b408a423b983a025c60f4239993e05ec6504235997a32fc0b5c6b9156605ac55a420d995a2c2c657419d99b2336c0c7c18f033a2ac436b8ab283a7332c0d68ccc83a3322c6448b0318c1002e625800b046e090c64281d1186e311c62c800b0486036c64281d1190e31b46378c6118aa31141228c3483a331d46168af3185d002e12382490486312411b8c3b048230ac11e8c1b0476074c1068235047207440058f891f0e2eaa005c00b177107460e88bc6847308e45e84235846a2f7a106c20d17dd074e0e98bfe847708ec606424998ba312a123c243046e036c6388c7318c2312c62c8c47187209166128c1d15d6307a0ecc1d917a605dc5ea41d983b22f5a121cc3d030a30fa11bc0db048230a206dc243048a08dc10881d917f22fec5f98be717d22f8c5eb80db17a9091611f8c08848708f460b4241848208fc11d8c0a848308f460c423f9802000c601423d981e05e4608423b83a608dc5fe41d3841a074c5f6420d846a08345ee4235847208d45e74239847208ec7c38f85175108ee0058bb6847307445e2423783a608445f541d3841a074c5ed420d846a08345e64235846a08dc7c28f83174d08de0058bb4846b07445e1421183a607645ec41d3841a074c5e5420d841a08447c18f81174908460058bb2841b07445e041d983a62f240ec820d1efe3df45d0420d80162eba0ecc1d11779074e0e981d91f023dfc5d141d980162ec20e9cbbf03a32ab45dd400b95522eb2004c00916ba002a0e7c00916b6002a0dfc00916b2002a0ddc00916ae002a0d7c009169e002a003c009165e002a002c00515b2001a0d6c00515ae001a0c2c00515aa001a001c00515a6001a000c00115a2000a0bdc001159e000a0bcc001159a000a0bbc0011596000a0bacaaf15562b120b9caad15522b0a0b8caab155e2b020b7caa9155a2afa0b6c00b154e00220adc00b154a00220acc00b154200220aac00b153200220a2ca8f0015050e544800a827f29bc005413d94d6002a09dca0f001504e6506800a826f207400341359032001a099c815000d04ae4078006824b203400341238fae000a090c7d30015047e3658006823b1b1c003410d8d86001a085c6c1000d042635e8006820f1aec00341058d2a000a081c69300050406347800281ff187400340fb8c32001a07bc615000d03d6309800681e7184400340ef8be2000a076c5ed000d03ae2f5800681d317a400340e78bce001a072c5e5000d038e2f1800681c3177400340df8b3e000a06ec59d0005036e2cc800281b3001c2cb800481af001c2ca800481ab001c2c9800481a7001c2c8800481a3001c2c78004819f001c2c68004819b000c2c580008197000c2c480008193000c2c38000818f000c2c28000818b000c2c180008187000c2c08000817f00242bf800a817b00242be800a817700242bd800a817300242bc800a816f15b400440b58a260022059c333000902c61978004815f0cb400240ad8656001204dc32900090266193800481230bdc000408785e60002040c2eb001101fe0bd800480fb05e4002407b82ee001203cc175000901de0b7800480eb05b4002407382760002038c139000101be09b800080db04cc000406b817e0012034c0bd0009014605d8004809b02e4002404b816a0012024c0b10009011e0578004808b02b4002404380e6001201ec071000900c60378004805f01b4002402d80d60012015c069000900a60168000804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9d22f2c71f1565178e11185e080ff054403f826286eb388c1ba8e248bc305e41c281e28bbf39bc47c8e708bbb16ec42a45db805a05ca2ecc739042605d42ebc00502e517566cc82391b2d174e6b68d4b1aa51746711888d1c49173e31e87908b871e943c945bf86ee107c1e241eb83d62aca2dec167156910ae5268a4715910ba62088b3b08150b7e1878549090d0ab647a88f115910a5e55b818d056e0ab211cc23905d21f14559423985be2ada11ac42b157908360c682a683a705dc2d2419d9146227c0b8411382262bc408c40db87d20f94563400b841a16f40e98235047a32ec11c800b1896036c62a829703a231a2005c29703a206746368c83001632722dec19319c9083667c8cf70b7a339c1068ce88b7b08f465b82c505d60a7e0c98ce2847b0a7c2de8293190608f40ce8c6e8b7b32641498c7d18ea325c6458b0519110a4e11e8c6b189608fe0ec8c50847b076406d8c5683b30a4c2de85bf047a08fc2dc81d88b7f08ec61145bd8b3a30ca2dccbf100c62fca2dacda5000e369a2d4cddf000a37822d1cded105237ba2d0ceab089a3aa214acf1f09da3c82121cf6b039e3db211bcf7300123dd20cec0db18b6090c2ce8237186d036e14a819d0476036a0cec59d1869064e66c819319b2067455b86dd19b5064e5588cdb03262aea13ac275156901e622c80788b3f2acc0fa80550645167661680ab185d079e6448c8b0d0619f40ba41e3811a020a03acab303c601d40f3459b8b6e24cc1d54599830a05ca248c463061212422cbc9330b6e20ac427459586320d3417f457b957a22842bd45938b621bea2c8c6b50e45163e447858e89773bfc25d8f008b1f22440ba458d914e17ec2f9458b8c42188c0b845899566147408487208b0f2ad42ab8585814205ca2c1cabd146a2e5451e424d871a093213fc27f156914962928abc815b0f5c05683dc8b031bd4558418f831e1b7455b457f8ce205d22bec219043605ba2bdca4f12d628fa2bcc7af05922ac22b9caed04c515c6142814d04c90a9655b822b03460b5c152456f82ce09d22b6c21b0105018e2e78063156512d62758463090d11d625a84b702e511ce23a847302dd15a627284f1158d157e44a889702e9156629a84610a55155e13a827b00ee155614381728aa319fc3408ac88a8b270c4df89bd138205d433c853f8cf62b2229eceff138a3c0229cc90d122205d2299c735159114c612f8ae704c513b62768aba8a5f053c1b4451d8e3a2aca28ccabb09b62d0426a4517929a256456443ad8aba0eb2289c46709a9144623384a089f317ec324433f91720cfa277cab70db21d443c944e3905605c2264cf510ad63d4a217cab70f5610ba240c2fd02ea1f8c42a447d8f561e4a21fc907120205d2217cab70da618943e0839887ff1fa41bfc549077904d658781e880771ffc20e8039938e2734564402380462ad455e83830aba11f2011c023156900de17e88508047008c27c403592ba10ba013cd151a5500966ae828b1abd008e01a803b004600c421f843d022e009c01c837f004a00dc55882af0702173409a833307fe2adc154845505aa1f2c2648729020e1c7c50384a2826b008c018843f087a045c2e68025006e2ac450081350e521ad427187230e3e1b4c3e582a8826b00dc5588039004e009401a803b087a008c018843f022e120455d89f309aa119c4f889e5055e280401a803b004600c421f843d022e009c01c837f000604d44128454826b04d4277864a826b19bc287817505fa1ffc42a8135137113be0118031087e10f408b80270c4e1152240ca010b9a0dfc55882af07020ffc55b82a905aa1f2c24084ee8a1f19cc33a842c89f300c4011843f087a13e455a450d92b6249227cc4e3156513be1bf84c908a9138e170811a89a72adc369879a8207281425140ef81de040c0b844d1901228041b144cb8a0a1282264c8250c4e2144325866f05f90a9e1538ab68983130456344c793662e344db4101820a040225fc6d9095f1a8c34d442f8f9210ba251cabb09a62d4426b44a189a62aea24ccf3303763cd2157c7ab0f760abc55b8483964e0a9a240c729020e1c7a23fc6a302e10cce1998aba88fb100c55e44799cde0fb473844699dfe3c044e989d502e9116e577811288af28e45c18a3e87ff0dfc55887ab0da604341ff8455881e2d1c20544539c8a395a227ceb7035e3ae2219cf550865111e1c7840a888b1184291443f81522ad221bcab70c6229fc3cb4435915a22d420541bf837e3d7a219c1bf1eb910c64df89bd15910cb636886b7065910be53c8a96885b298c52f8ac8885714a4592852088532ac4381870b0de90aa655b82a916460d0a213c7ab0c4a192a212ca7b14c61f1c54b410d95621bd408686f28837106c558441d93622e7c4da4107820e2ac220dc11f023a1bc2204c94912661032201c53b043a14921ffc631104a192c42880f705f90ff63a2869a87f714ec29243c387822cd41e143e39566142c19143d58e561cbc56443cb9dfe12e478043c795621c1438686f487773d242a58f4a876b22045b3887e875b087429543ab909e2e4442641bf9eb206fc7ad4107820e042437843a18ea61d440b8438991660e221ccc79517061e6a1cbc88913ca21421cacb4908190e2e3158648820304043794389916205c20f6c1ed15650e1e443888915910e063248b6d0c8d)) (q (ReplayFast.packedGroup 6 0x34022e1cced1a0116a62d08f030dca3bb22d0c2ed0dca3bc2176c5a105da1b7476645a18b423b72176c2ed05de1b5c75042ed85da1b4474542ed85461b3c73b42a3851e1b34730428f851e1b2c726428f851e1b2471f428f851e1754715428f848e16a470a4247848e0a3c15182ed1b91091e1238e00851f170c14786c71b1d170e25f86c51af112fe25f86c31ac912fe24c86c11aa1126624c86bf1a75126616585f71a590b2e15082cb1a2d0a860c982a11a05064e14c819319dd022e0cd8ab7030606842e18ab0810705e4045822d01051146399820b0bb10ff636f896f02f61adc35283fc877705ec4ba8751097d0bd6542868a80cf114403341d983b21bca11dc1d918f208ec24c8c908533076414c82f518f50a5614a83ba8ddf0a5437746eb8dd61bba392cefd1e1d1c8e77d8f0e8e433bf4786471f9df63c3238eced31dd11c6e7698ee68e333a5417947179cd63a0a389ce6d1d011c3e7358e808e1b391472c47079c3e38ca382ce211c651c0e7108e348e030b6470542459b06091237dcd8504891be66ad8d6e8def34cc6a2400b8016348a37ac00b1a411bce63c829883b31bcc0ec8c528de7313c63342379ec608da175cf61046d0b167b18f66853f3d847b3423d847a342a146c23d1a11002e11e800b1a1908fe1468cf0847b1bcc14f82eb058a08fc11e8cb88de70a3467a46f1851a33ca11bcf65046d06fe7ab81be87773d1c1dd46ef9e8a0eea2f5cf430bd51bb67a085ea852b3c7414a46eb9e360a522dccf190b711ba678b85b88b3b3c542ce46e79e261672372ced90b431b7476442f39d4e0bca178cea505e1113e751844f0b423ac2227c44f1d7d1b7636b86dd1d3a168475646dd889e3aea36bce870da339cc367ce5d0d9b3924365ce3b0d93389c2eace110b53091c6fe42d99b9e0b62166cdcd05990b0e6e582c28b47371c151424785da168c2d48dc5048e37522d4c5a91bc5168e2d18df0848b3654122429b9b260a6a148cd91052116d66c6828e85db1b1c17685b51b1617546cd45b58b6a36a2363cd750d8b3584361cd4d0d8334dc35fcd290bef344c165ccff0543064c6754299991e08ea0c9c49903260b2c1508cb1191a0a620c9c19319b9126663b82f5989e318a108cbe30421090e5f08210846f0bd411b82431ee108de11b8f7885eb0bd424c82431edd126611b8f76852b126479882951e4d126624c8f3a8b7316e479782951e4916e624c8f388b3b167479682951e45167624c8f3685e70bcc2d08eb485e7113c76142f185e2168475942f1889e3b02177c2ef0b423aba177c44f1d790b6616c82ef048e3772177c5a91bd50b662d18df8859b0b3416c82471bb50b662d48de8859b168c6fb42c385860b341238dd8859b16a46f342c38b4637d2151c2a30586091c6eb42c38b523792151c5a31be5091612282a30baa368a151c5b51b610a6e179829b0baa368214dc5b51b5d0a4617882910baa367a148c5b51b590a3e177828f0baa3672147c5b51b550a3614682d9047e32d4161428d8326338211dc23b059a0a8c14d8cb28477064c66f42118522167411d828f04220a342dc45339e52280c795412585fa05d442a812510f90be647a88f10a660be22abc557156915b60bc80a30ad905060bd819702c605022f9c001105e20143f045cf82f217dc2f9459195661ca42c84595956e1f042e74593800216522c6cab10e5a164a2b9c1790b1915c6142814d0ae615c235ec22b05ae068c15844af82f612ba2a8c179014e020a2a2c1790ad914be25b852e89f326f44df85510a8900d631484f88013002401a433788b20cda212c009084909261248ab08d770f7459c83de83c705e4052837d0446078a35cc3e115e20f6a0e3c64b16d619420e2cab1038a2c1c0e3410182022ac222dc45b022d0cb64bd832c87330e6455b40c1830a0302358c7211565149e2938abc8a43148455e45298a522af2003c0070fa91abe3918ab28d571bec558469f80021f820ddc1bb142115d60e785748d371e5c55b46998f262ada17fc00105fd17be00185ee835f06bc4b4469782f6050234ac179010500ce0bb803283d307a45594515837614520f2c1e51565072e0e58ab0838307045584693838e2ac20e4c1c91561136e26d8aba89ab135455d44d989b22aea26bc4d715751a460bd869a84f309e455a427b84f62ad213bc277156909f613e8ab489bb137455d468f8df22ac2346c6f3156119b60e78a8a8cd728e455e4667947a2af232bc009152d195651a8abc8c8b1e6455b4643947e2af231fca3b157918d651b8abc8a47148c55e42ab85562ada319c1790be515de3cd8ab6853b1e4455b4293801215da11fc29d0526324c0e88c891916325433b8c7518f2319411f8c4a85270a4c3198293189608fc6338c4f0522167411d828f042216e41468be115ba2f8a319cc6118ca312c11f4623842e188616b82b0887f39bc21f8e708c3f2adc3c98b7f0f2d187655b87ab09dd070e0e18ab08c370d341a9816e8c331e9c301864c8c2f2acc0cb8163048118562db84268c272acc0ae81f103d9184653f840a8c130b84302c05b021d17f668787311a2117c6232816e8b4b05dc41385cb0b49092e5598729049517b626d8aba8b7316e45fa43bb87763d3a2f5c3bb1e990a4e1498c7e847708ec610459d8b3a30c22f4c3451575179e55a80a905c2) (q (ReplayFast.packedGroup 6 0x231e55b8641118d0f6e1ee8b3707b5236e18a817291b30f1457483be88fb2adc3ab847c918f031c06188c7156d235e4dc8b791365235605483dc919b2adc0cb818915662ac43d5861e91931eac0a38ab0918f1e943ab869887e3000c1f88172918b02a455a48c3800605d2460c8070d3d09f64a984d084f32ad413e8aef04f107a655981e915c207aa45dc23911762ad245fca0104dd22f60b88301100e20ac34f48bb815209d2036c06d02822ad21b0c5b706c122d60548110915f25241bb841484270ddc21c881e8417343c688820b042605ca455c0a907ad15fe337857e888b2af429a84448c7318e436d85c90ea90d0631e8340915324f44a38ac891470c44207869e913f2adc3188a7f0c3d15de3128576847f090c67e8ab3156233a43f4823f1a0a34622d0c833106a084425982430b411c66419871885df20d441982ee8dcf14cc37342ed848620d4419821109660bb477a444f9066113a378c2430de1168e25985a2858712cc16142cd89660b32380c4b30e010a36121828c9133090c11f41938422090c0c9423d848608f2123c211048612cc12344998486084424c42a3842212cc12182a28bab084412185d4897f084412184bf1aed0b2e121821105950a86121821105410a66121821105310746121821103a11bde00586f6851f090c2598211051d1bae29986ea852b14cc14a46ef8a661bba2dcc5330b711ba629986e88e3b20d438e471b906a1c6a178c83305e10bce4198e9705e5225e41a8ece912b20d476845638c5218b40b84443928e19b2172c5630a02110c1728292911f059c34b419982de093418f83d6807b070c01e81c8832b06540cc816e877b0c3c20f8377077922060c78ab1031a2aea43fc1a3034a05ba439c0251ad52186558858d0b621cb4430486f82ea1cfc3ff89b490db20143ec486b914a229c0b847d1949e1f42433cab10d5621865ba858083cb079458d81ec90bb2aec285819f09410fce2e68a0110ed0fbe1f783f3158d216e6458677191108ee72384790475212e55a856702d209da424c73f12d6131a421c7b50d19210610882430542009c16585fd19f920ee26a8b5509ad20e6418882192a624921bac3751c2e37ec70147fb8a663be43f587250dde1ba40df86ed08662082207c823104e05c21cac395081d1bd6226895308a9002e12186f5107233ec41b87fb001520e6146800a906f1fa4673483595763b142338ec6848732b40ab8cae842308442dd824290673a6c4a48e9890433da411b47fb847e08f231dc63b0b8e1d5235cc5fd19d1014e029802300650c5e18b83e70d711f8e3f187fb0d3d207e21184168c6f18dc31d81708f3f19c42d9879f103b2da4325481b8ce619d45644819812e180c1e1481790aa215c2dd84ed038520563da85b70701204e55b819b10230b6c154480f956227ac356837082672144099884e86370c6c17f480d808200ca400c0eb01ce191a3fecabb031a1fe627584d48fef10e420547c585fa1f140ba47d192d619aa353c7d110ad092655887290d4e09245b186aa8feb138456347c9956e0b543e447f18e5205d23f5cf091e160f2c7758ef2840f343c1038d108a87150c2ba423b9c9e07667318e7883a307640e8823a8e77343c39d8d108fd3343c0fc8d1087eb39bc1fa8e7085f30be40d78ac88fc302a408747df9a1e1ce468847dd8a6e14aa29cce6f0a7239c23edc15309191f663f2869e86a30d441a5816e845708ac116816e8faf0884111816e8fab21ec5c5887c8fa7343c3998d10896737041888dc2896312cc258469d8d3a1a423e8cb6310a91f3e34881708f9b0b6c08747cb9cce39f23e4c19b06851f1e17e81750ffa22023e2c7ef10a51efe1fc8172896312c456347318e622aea3dbc5cd09a11ebe55b8343162e0aaa3cfc5b30ce2193a3cdcabb09d614623ccc5b713d6213a3cbc60f0c651e5628584a08ef71eac3bd45e78bce1e4c0b589ae8f272ad42b381690bcd1e4616b810e8f171e9426947898f4a1d5c3ce47859406135a3bec279161e09ea3bdc6d30f3904f609e8ac88a9714d42a54779861a0f9c1e244cb8306132a281ca030a0621da3bbc1a3034a09323b2c4670ec91dc6371818d05391dbe55e855d08051a6e14e8b7d0d351db611482270dad1dae2d681d28af315e415b869a86472ad4142815d06451d9e37086df02e11d963988ab30ec31b8c26a475d831205ba3adc43d082d1d6616a82b08eaf1b6c36c81708eab16bc0e9474f82ca1a5a044c39101111d363f3869e8e9713a439842018aba15ac32a41fb83f6080419247438572085c158473f9382270c0ba473d8336060c558818f08f90c8e55a827d15ea09fa09acab3026a0c8a2a5c54b0c6900fe1a2803e8e63135458d84dc8be3118c2f8440388062af2393c30905fd1bce0f881f50649058e0b186968dcb07c40fa81728dbb02541de4545887a105a044c0a70112151201fc03f033e00ca36bc35506ae05ba368c97312ea05c2367c97310061a7a18ec4791cf9073e49881cf0f6e0c72366cedb1de91b2e76d8eee85df3b2c74f82ee8d9339d4744428f851e3992363ce4b1cc91b167258e5e8d8738a471e4247848e384a360cdff1c2516d66ff8e188b4716d42d146bf9ac635da352cd631af9126624c8d4e8d1734e46a745f79a723552165c2cb1a55064e0c98d068bb333b468345d58326) (ReplayFast.packedGroup 6 0x25947204a29943234c2512ca191a5d153e4b28e428a5b153429b86348a532af4296854f0a51288e40489b8809f013c0194a21866a102a50fc441081525f635a89c313c123e604e81108d2f052434b4447808226720a6c43d088d01ee558814d11f201ec13149398b7a22ea352c6a5052124be55e8a51125d1b2655e88a11271174e0a9897c8a971b2470744c989922ad20fecd590ba507ee0fd81fd01b514d629a8abd0a9a152c5cf863e943b19345b086509437110422a4523957a199c336842c844b089429141638292058a50ccd25043e349a439cab51a96355c439421f843e2ad24f8cabd07061112290cabd13e2148250bc48f161a122a50ac12d0221284e28382828fbb15743ee4a1186ee1dba507c8dd1ded20be417883102e11d760c8875c941b1afc2d14083814e0df404147af956e0b5c3d748e18c5e20c447042658aaa05cc049826494171ffc43e4a0987be2bd41f04a07825604dc46b4693956e0b5c3d7414f829e1a4a502cabb08c20d320a0c14b028127de4998949082909fe2aa827e85330a6462549f59a7e354c4bb4971815225c24f9c7bb1c351f6e27587da880715741bd84028fbb11841c787dc93e32d4c29247478e8a1d1c0b849ef88c2148a42dc15104bd0a6614c81d110b631d231dc82d0c7527b621c899693c713cc26b49e1936a2e3c4db49dd8b9627724efc2d7134522ae2b388aa93bb18bc3b549db956e1e9c30f49d981520f5a4ebc2911ace35ea4e6c37902dd0f664808ede87af0f641eb49c78a5e26b21eccb4507b1190e3218654938b08ec48049ad864a0c5c1ee809f02e526ae0a484868523225414845a3912a168a14dc89505351bee44a86fa848b22541224247912a091a4d1c43d06ee02a435d802d0649190e5c086429343189c499892486270c4c17f499f956e0b541a1499d80b600ca4cdc0a90315266655b86df0b29265e20f8377082d265615b8758932716dc5584991928216dc324498f869e142c251432b957a228419547cd80c21f324c5c153056e1f5c046825c93072af453f88ad0ca925fe31287a70f3912360a884b7091925f62a4825c88cf119c55d45c78b8e2572486cab30b8a24323a0cd0f0e8234424bbc0251acd25d64d78b9b1361125e24b8eea8d973c14783853d1dae1b2a4b9ceff1e022754461468f8d562d8c34747ad8f421eb456446b18b8a1cb43584077956a0b5c13d807704e925c616b827480a3014413d44af92ea12ba141c28905062b1a4b7c60b0b9d09e655a828502c209e22afce230abe38924b4c0a9087a0f5a33cc6790cfe11a244acd890592361a11ec895047a259c682423d847a34724b3cd0f1a2233f458f8cfa92cb38e41c98e3691873bfc4618f0092bb18b43b549558da21f3a3b0c8810ec22ada476c2b7031a188a3f2c0e902e911c610c8471111d0136590825a80971134205404582e61554049804b009a0114060469f83360ac2241c43d00590af655b82bd156e120c1ae419d8fca067434f4759842e1d6238ec6250f391c6e55887290d521a3a37cc7e70f3108161318aed04c907f60fe82050649148e55e85370a45051637c8d4b1aad04f649588a1124903de32580f70c91005e0a2813c8023004400b824d063210e41eb45db849a10f405685da85e70bcc38e42c385e61c6a148c29105850a361468d1c912b08f468f471d912a1c72227c8951dc90b662278e751d1d0b3616684b305b2383244bc2cd1c111eee1668e06889f113c44b42f19d260bc2164c2c90f762ac2466c61b02de17c447646dd8572066c3ac46d58a921b72037c1d700dd01c60d188cc80db01c40364577956e1f042bb463b8daa18ea436c82310d91f463e88abc8997132c55d43ff8fca0ffa3c5c78b156d1b3e45886ce8e972af4527896b146d117622e831f0e4d0d3655d83450e950c6e1a6831a8b4b16bc2d248c3898a230a2c9c46306f20c242c9474f88e21d3a0f2c1e51565254611683910aa11a6e34d8ab684e3025c13845d98de217624a5c16b04fe0b5c55a494594ca190a49fcab10b6e0dc427685f10a3124e652a863e926f11bc238816e925f1d2431a490f89fa141c487492d88e60bfa469c7f314ba234a494c25b02a62ac2493cabd113629943e8491389d2135218dc46f0635244674882f0921f0aec1598ac6921b1cb4357490b8912123c0ab84ed0d1924262208416822f045457081168e331c6438d490785420b2c01387e919f5046608a8ae302310116022804904c1240e73c8901912e3a3422742099a1e0824688477d8efa2ad2026c04d00d60982025c04b00a2098247fc64d16be193a3f8c72d0fe123ee64581291911149e02585268d93388c5a18e2485df1b2417744e3905a138a293c05104bd148e55e85231696149a47ccab103962b7c0e448f5956e0a745b7864483170b5c08a4187830e062c0b748f3956216dc3dd868c90872ac42db88428aab0a142aa452b870614ec29541a995661ad450085e516fe1aba03cc549061a01e2037c06f005206a23fac4e70fe923c61bd855d0ab123b618c83790e4d239e3da856e91cb2ad416b82890aa602a413d48e18b961b542d5c5ab03a5169636a85a48adf24cc2db864a89832ad42b3856e86830d0455b44bb9dfe3c0425d84c091bf029434a48c3898605cc4e988c291bb225477142418a1609023d4c7a913ce19b23a7c1970e9d)))) (q (q (ReplayFast.packedGroup 6 0xe4c45084390a162b8c0cd8415145a250c2db8ade95c7065c3d58ac4807f022401f816e8e3b25042db83aa8d331eac34c435f8f561c720cbcad1157a0c442858a7f10ba128426e8439032e13b4126841506be25242db83aa95c30b8455a44df8336137a34cc5630d3107fe0ff817295bf0c441d54add80e621b41d0439f873e0ecc20943078f5618941cc40878622021c183836e92570f2c782436f92560dba197c2e1065d2b6e27684dc95a7067c5694a2d89da13621b7c36f104a223435349e3906e29da460c06105c228b23a3c18313c51ace3d287470d3102c618088c081330264058836e8d3b1acc34e4a2d889228b256cc18f09412b5e285885d15a612824fac9f51dfd2b56220840a95a7065c0b7403f80be00fa568c7dd15692b3e21c8416959b1d243d28ac48fef22841c987f690db25e44364acb8c7e2e7c31a4ac58d322dc43224ac38f4e2b063188698957f359c14d4ab98ece2572517c7bb145d2abe0968172923b0a6448e46c9957a29fc3644aad9c5e153a48ec5d914ed0d2e48f891d05390c661a583188d83383c2e886c095571b5c26a4aa9887a1042553c56313b50b161aa846309a908de1628236954b29fc28647cf85fa1f3a1dbc3b7090d14ae10e852a826304c464547b792c21eda4aec5cb12b92a8e405880912d12a8646f86d68a1b18f42864a9f9cf20bc254eca3105e10af655b818d05792a6e44b8e1a8f9f171443e47c785fa1f1c2e287d488e31d9c3e74189831211c21d4c53b06f60eb21cec39d07520f72511ca6514450a7e14f82ea95332adc3a487a7113d2a5e35a89b0952b0b84054843d10810fee1bd83fa952707442e14a2f9c3628a671789ec944b107c2064a1b81461a524c5ce691cf922be0548116841f343c1078d108b6b16d42e88a2a8aaf007c04e855688a311446874015802a00344c5419d905603340ce46fb926622ba166c6fb0599091612282cc8e031bec380470d848a1c02162c1bf05890a7e0df829e8a9f153c3864a178a9e39524f6c54f1ca50a361468a28847b08f4514429b9b020a6a4eecd1b144915ae2b58ab48c6f209431b433b867627b2485c17d1215263e3188a1a8807100c55e48a3905a27723eec21d0fb9171e37085c68dbb263c55d4079803e006c03c46bf819603344514639842e1b72235c46b145d117650b8eea80e7209c31c406d80e601b21bcc37908b917de2fb8ab48b471afc2d14a19821e1e4450c4187856e061c31146ed8dda3c024cac0970d2906061a38180897f02342b6417f82fe2652223c4bf0b4506060c084469523024c0604a678f621e8c2184a6194c23bfa4fac9cb1e0123e609488f88caf299c32b48559ace1a9229fceff1e02274478084690cf2272c29f45f79a9627d2073c0e7038d047e08f89b0804f009c2fb46bf8932009435f44338dd210ca0ecc1d905e108fe11f8a248bd70ddc20f84128b1715fc2c5864e891f322c0968c8888670a5437381bf0bd60b14219823682fb123c584848882c705f40b145e58fda221442a4131991204be097813081c303a407085e4950b2a142d145999dfe3c0423484c509861662547c187054d2a364e087ff137128be0be8a2e91ab10f446a4a8b85c2043a290cabd045e14824bbc97715692a2621e8410950f113c77b42b5856a0ac2542ca530d7d0fce40283f281c7038c3244a8390160f5a540ce17145518de4ad8637027908961128abc94fb35fc14d4a17892e127c50b4a779a322892228c4511a2128ae7168a2a811f15540b9808f04b529c6170826c94df170c0134a6d844e08a40b74a6b9c9e398a534cb2104ed298651a8f0085d310f41744a5d84be2c1c1304a59804e34fa52bc77d015a1552529c0270d15290e19283e0947f17ac2194a3d814e178a399c68b141916166878d11041606143994551800a079a0e1c04103850f861f083dd062a1612148cd7b052102160538551015a02140b94a3b815201da51cca35090904c60988ac6946f02a4304431986320bfa51ac4c3098a05ca408cab7102128ce55a80a9156a0a0c1688276917708e445d8ab5164202a413b46b18d622aca518ce511cc611e473c4a2f8462058a516c0a9021d286611c829c8d870ae431146c18d821b0a32bc7c30cad2786351856292e31ffc43c496585ae0d0a483c971156923fe35a89d513c12256558872d0b62160241accfb106a2aca071c0e30c9921060568556906b175401386b90a651ce628b892487e339bc73883f507e214e20a3c14702dd1cce399873902e911c60a38470906710f43f047fb830a05d22cec1530b39095e1bb8256809f23fc32785bb0385008e011804e848f091c36146ed9396274456445ad8c5e16b4324404b92a6012a365c9d302e916a67758ef30d95131e0b584c68b431bb4219459d8a9a293c243406580c60192299ca191896241a264c4c90ff512ce50c8c4b1081090e50c8c4b12ca22542d0421192ca286462588950a66090c41a8833096608442d4859c85db259450c8c4b112a0bb2361c9650d851c364b2870c88a7259422941939896064a123cc4b1432091a24ccc4b14321262151c9651432312c44a82a28bab312c2ea44bf9896286425f42cb9896286416542a198960a820e8cc4b03a1009e50c80268def286437b400b9432002c6998d46851f259450c8c4b112a0a3a0dfc4c9037d10ce26484329457) (ReplayFast.packedGroup 6 0x1fc55082b90da6018c49986310b6e15bc428868309da280409284650b2207842f6407f812e03c41b04071808a2aec1ab8355002e08ac20381a3031a21fc5508ab1012e02241b04045802e2aec1ab835505ae08ac1a1887f014e178a00bc4070ede2adc414801712f225ec02288b915720cfa022cae7156e005c4bc807115760d3c1ab8355080a10042038829156e29fc30f82c912d62e7c4bd897908ce28042be87dd0c7e050c3af8045148a18dc09e894d12b202a403f86d30f420f543d685cb070e279429889a5037501fe054854d156213ac0a987db0b3a098c0598555007a120c11c8770808b0b2455b85490ef2011455b86d30b4a0e8434c4045956213ac0a987db00fe174c18b804480e31d4c5754017956e2aec1ab8401080e20a400b88b7041621b440285f30d7e0ffc36a8a19012e0d84558401795760d3c5008ae7156e29fc1ab8355080a101c4148017115a22e448c876715d60d2c30f859504721f0c3de860b0152172c1b1830b10162a8c50488ab0ad615741f3866702860e1c2be813f098e09fa00bcab71052005c3a98ab90741005e55b8abb069e20a453f834512661434054835706aa15f4573892512b225344a98405080e187c1008ae9053a1eac55887a30f620b24500807111920624520887d102e172c3858311136a26bc533801713961194275848a853b1b5c0bc8767053a08e43058840943313ac04681530be22862575c82915720e82520c889070e10b446b813f14812ba6405880912d12b9e3188ab6943322dc06380cb019a201451686bf07fe2bb42434517870e145c18545cb80c6172c1d08a1895c70cfc4d0460b8152120a16fc15305bd17d62fa860a85bf13dc16f49e99576128458c84dc92572aec231834c8cdb27a4524866c906b20d44954acb8bf611f23dccacb157919b63dc866c95bf0c3c1bf4ad185921eac15544338a920c2421949878d6e11c44c389b6897312e4568425d811a086c12e455b911617ba258c421083212c2026c1530a9201342e9425b850e096a295c55b0a552b7615182ee8f7f39c41fa87be95b31d24528866695af2ac4350884295ab1164258836884b7024c12d485396c2214a568c15706d12b3616b822b06851cfe3d3864b0c9a16cc2ff873e958b024c1f583c090c32ac43d586d310c109fe13f8ab48d672adc53f8749118e1aca560c74914a219aa4c7ca4f131d24b6496816e955f11240884521957a0e3c290407780ee05ca545cab70c4a276a537c18d0dc62ada3b0c76109a924ae67d8ab31562339c2fe8a6e8dcf18ec19681708d9b24cc3cf4137947e04dc366892b0dcd025604b809506c12a2673d890094e303dc3f8431785921eac046875d0079057e55981830a0a0c5c2cf8ab30dca05cc0af81e8945b0c040b8833f0be522f645688bc936707c40ae81ea935713ac4d545a983061dc45594595956e1d9c2ca44b59566060c285805888e31adc238443382a612d209bceeb1dc23bcc2d48f0b086504ae412813c81f32acc285806101f101a609581371365011e034804707b9027e00e8019013e0c941ee49fb849a22aa2fbc2990de2341453b85f6863f0c7c45546958dd21a52446c88d10f90b1655d818309d60b124c7cabd14fe228431a498395621b4c12446fd8b6e27ac37e47cd88821f324bacabb030613fc4a1c4e509ad11be55d846f099524a61bb8a88888f352c22346ed8dda3bfa306c9610c1a23ba47cc0a31515230623384610cd51fde0b786d713391d364a0803488eb116423a87da8e7b17c44a145cf81ea173a360cdfb0d81137e30084de8d2b1bbc2d0829e8c17182c319420b900a1d32103c08d0d2907fe6878d1104162ac42fe8ab3040e07fa368c2c90f5624a231cc56b156a02a40564617843e1d2452e454386ee15120facabd14ca260a02cc1f500b204d20a7cab1064a1bcc0a744f589ea150a298c88913f621f2288c34f131d00fe1a7803e89bf25042db864688ef054425b8488882b2af45278414811f0e84100403f807e023a0e6c2c10399017e0cd84d6807f2ad401f84770f5616dc0e3867700bd067627189a0807f00fc55a808908c62b4c5a8850b09ad00fe55a803f033a022456b447b8f821dea23bc62500c229c455a44158da218d2209cabd060228b21cfc21d15690dbe3d58ac0865718c439e4319843e085c23e419d871a0c6207ec2e7052503e61708616813310bc67e409182d625d201fc34f007e018455a8a70811f01845388ab4810f2af43a48a7f065500fe55a803f1282185433b805f8872018405482e1023500fe047847b08ee119420a8439156a02442338ad1157a0c442858639011200fc2f88ad302ee017c02980330132155407c81970a62087c07e863d06de1a6c40582390f82067404382c909de18da07ec439073d03e645088a7114a0e4c3ab8413159a03f407c4415811e2b4455e8a7f08ca1b740cf824d15a9065e55e874914aa2b2a047cab5011e230209dc8f9155d023e5688abd011e2b7456887f71579023e2858ad9156a065c5688abd0622142c20a8acb1496291409d819b09be18e428884ed166613ac2c187ab128216dc53185810c2a023c426413b832e1eac562408f8276206a043c099010e01d40b78053011d28b65328582828308640a040f981f2096a4a1c16f0afa050220ac1970a16105459984df0f562b1220acad1157a)) (q (ReplayFast.packedGroup 6 0xeb20d5c5050cad019e03381aa82db18c41a1415b957a0e3c29241598dbe25fa0aacabb01161e52003c16d02b605640aa872b0f5a001a3e2ca65158115d64f587c486ff02341bf4547897e1b5a163c547058e10842ba45a780c20f8a0d3c5a7034d1b262f8879a810f2af40438b9f0d910de61aa83788c9f20743274877887a0452145c28b15690fbe1158a1a842b08541f7482d89fa250a1c6c43d071a102a2e3c82d0b8d18365598cfb0bfa2172299c87314f91406538858089f70adc54743e191ee1832120c18304810ad616782b484ff13ec2808ac684f70adc3114091864a2ad4521856b01210286299868a80932ad4050804904f507ae0f58ab281232ad41f08a0915ea202c18a809104fd146e233856b0a3604fa382c7a30f622b22381c56b120d1ace38187050a96386a2e1c2990b85177635985dc90db25dc148485d9a0a29da42bca3b1569214e4b581f48eb724a4009875a907329444b581f0906b0d3c55d483191da2ad240fc8251549205e21e899a87ef355c6b540c1824e0fdc06047338a661cca035ce0f0ba22a02024c04900d60f7228fc7410a3d01c61bb807088871ec453a8442902315fc3df480f869e1dc224fc4671406127c4dc47fb8ad6235a0f8c56b0aba199a0f5c15d03e207aa079c0f315791efe3d387be8e971d2c55847f792d62a32346c7570d521a323f2c6a90df91f6655e875103e91a9623381f48933126401286a486530a1419447cf92f2201435f47bf8bfe28723cbc0551429154647d873b0aa207fa3bcc8b30f2d148e21585228b7f0c3c2df477188721bea3b5c3770ef11d7e55886d915ad1d5624785988e9716dc346430386060c4a3a3c91315751c2e0a5888e8dab2ac43d2880e8da305c420781ba8657066c1958ab68d672e1c42846ad8d5a17da34cc8b711722adc3ab86b28caf11642f644f391421d2a0ccc5670331070e55884f30be2054c0e1432f9566067c02d832e8c832aec0cd86dc8b83055c0a983708b4b2af44b5892e8b17030c271865683db275454b41eb956607ac57281ec8a3f1cec3fd81fe816710fc00180b28a2b256c41289a08a070d541c6840a882b2af4452841480470d5c011409f887a115204dc09b0a2901de2b583fb013e01da15ec56708b2271a13ac16f0be21a5a0e9cc8b027632220d3c5c103a503fe20787d881f729a413a40f5843e147a079ca65011e2e0432a40df920211e473c40ab8156037c3208ab71576066c40840df91462aca055c6d10d32248c3208ab712a62aec418880901be069c43b834f0156140c25140ab8da2037c4568953106219044998abb0d32248c55b843d101221dc1a78883110a222c06e8a6502ea02ac06380c50c1a03ec36a858a815703fc47780ab01ea03cc3e68ab50c9e2acc15e870a8a07202443b850b0a062acc2d286b5156222fc233879a8e17169455840ff81fe03ec32786d586ee207a368c6411576280455988128d3322b44a98933106218bc492451f8a3e1952320c8ad14fe190449988388caf1b6c3aa465381422a42112cabd08c2089231cc04702e518de33c86ec825304a406045f795621d5c346436586ca067c4ce45f380c620321a9c1c701ee1f920c5cabb06a6217201fcabb031600fc5584327956617345008326884b27f421245e392b604aa2e5c345031514be275852e86df0dbc192442592c610922cec6d7081512f642988568877202c4048a08851310f42084233851208ca100c55d04020cfc55e433988760a4a119c4bd067108c611882330c3514ce14c8834896712cc2998ab085d309341744595904e1daa298c025156914ae3128601128219bc2db87ab0ca50db6226836d06c5143603185cd05ae043a263c43d132d122e0628986851b0a34687823d113233a46738b1d1a21120e54a8ab4810b086c042447b94ae2ad2238c0c508e104ee33b813a88db11b42954457959a2ada165c2cb0bed101e56987f6880b03443e740b1819602c2200caa7156d0ffe4568393013d0fee5328638865f0cbc559405980b22aca1b7c9b315650d2e3d386d0841725b4105405f80be2aea183c62508f50a761b78ab684c70c1c55b41e195862ada0ddc6e112b9062e3a38aba830f0fec55e414393fe195a0a0cabd0cce2e5c31a413f88ae2af209ec465028103c6452886c81671efc737408f928a2af2027c01b003207fa00ec021003a07fa009c0131575011632682c9009d004e1ab83550afa004a00bc2e10c15004e1ab8355002e2acc02280130e79022653f833f011d011636b80a70bc1005e50880451576005c53f882912b6101c2e389a1067e05ec25f86d680ff29fc2e38ae280e30c9450440179422011453f8abb002e0d3c2028407105202a43c88063140201c41b18805126618c449288b915720cfc0bd84bf0dad01c655d8071002e1014054879100c6062c022835706aa246c03f86bd05721af41648013110a061c558856f0cfa0bf43f881a90e7901fe55d8017080a02a40c5804506ae0d5411584070dae2a8404b807f008a2aec00b818d156202241b0407f8c4201fc15b8ab080e3280400b84050152062c07880b30cfa2ac455d835706aa08ac038862105921e44031834f105221ec48d82b90add03c600b8abb06ae0d541158071056e1882059c01715760d5c1aa822b00e2188416484050152062c3c88045068a0d3c20388291562) (q (ReplayFast.packedGroup 6 0x24cc19f881e8063208c1c0402f915a139a015cab1005600bc0e581c116322aea017c02f0086116a015c02b0062116a116ccfb156608b42ea86b8805300a455a821d11e1183655a8d4b004a2a121bac67908d21a04376436794520dd43d043419aa6067e01289d680a32ad404e80508053069455b81a1157a29fc0148191053a2ac2087c30f06cd00a60d28ab70c6205dc55e81a5156e0e8441588b7033e2acc53f860d156a06841a08029073208e40878a7f089a24cc492410f8152043a306c191156206943d58ab68ab3119c0fa454f88b62ad210ac3c511b20efc04b89490f4e1922107cd0f1a22083c10a81fe8a9723ec0ff405180a20462290c37b0ab1146633e85ff0c8d143e2758191107513f655887a5130500de239803689cf24cc35644e188c20ea455a44d386fa273222bc33714a623ec22843818fce1b3a0d0c18f03422ac45378ab28677134c55b4321956213ac01e42b99cb628c2157caad040e153a142c2990c1a33a213dc3210ace11244ec426d9526294a130c28510b508ce04b8616845b33ec3dd421394521e84103c54b1c2d00b6054802c816f121c24480b70fe9054602e826c825f063413d40a7814e0df41034009801223b4558412382ea1fc42d8880102071a0c2f74009947a048c2f884570b26002451e887f0a92085c1098377025e10e41a785f11142115420b82af0c4e252421084190b6e15bc3248677012e0a1c26b850709fa0a0c12f826102a2243c1928102824704bc2c98a3d10fe1462081c1730aa608ca004c21310960ddc2c9852108720d3c3da82b908ce116419d8455082e25242db822d0be221fc0bb84570c4e225c2b785f9070216dc0e7832d02060cfc27181710fc615fc35a800913ca2724427812308390e063208ab28573084c3da884b06ee164c097852108720d3c3b885b709aa069443f822b02f2029c4a88455012e0e0432485ad113a248c48f83010571002635a850f136e00244e7881a88af10e4054805d0f2108b61bb8439014e08b44a880970702192444e8923123e0ae603b8642825f04bc21c81a3057202a43c8805d0b26233411585e0825f0ae421c80a90f22017440b84eb1562139c2708b51069e164c109845508ae08ac1578631094223942b78507025d0ae621c834f08aa0d3c15c893506ee2b3a15cc4eb156213b421c834f042e0ae42db859306ee152451e887f082e0abc20c8381012e190455983710ec6139c27084ed16a217042508a1304bd0ae615c88a30c45148655e855d0a41228e0d181a5119a029c11685e091430694029489d88920b5c016484b845e23c235cca590d720b2a3a5cab113d61d2a3fecabb0dae1ff220acabd043a10523accab501521e4c590884a8d9726c40f686ca85330a6453b89dd12ce170a0cac19505721d62441ca0d03fe294a148c02713ae0a4418ac025110503ce1c480f2803710e400d831500e10f6e2a983da912f108c4a488148ccf10ac2168666911f294c41b8336910b0b8445a41fb8aa61df20f4cab303f607a2269c7ab09a5091655889eb048916be2598872848b16bc122426980c209a2292c9530a49220e6a48a5290a716dc4998850905b2ad46a580251aa62afa0e8c1d114ee27744b38a928f77220c68289dd0c1a33a454946f79562339c2fe891c8a671bdc299448b893212cc0a28873111d01de5328076819b033424541939106064a3d0ce3113d91d167188a168a9f38c42a746f19c5e285a359c8970d651b2644b8e1c8d171eec359429b9ad20a6a148cd6905210a361468d408bb30a346a1400b851a002a11ec23d1a8112ce11e8d42893308f4005433789661a2a165c4b31a7d0a6614c85d883af0a6437841d183a21762037c2cb0931019e233833680cb075c014806f00ce01920acc74502b10fbe00683ee8be71b2455d44fb89f62ada1a3c3470be503fe06680fe851318c41444471819a11c23cec6d30f7a1e843ce479592f61e52173c4e905cd084e1a782128f5320b455d424184822aca2d3c5a7156506ae0d58aba8e17214c55e465386ee194a2e5c98f15790ca61948ab48b172b6455e454184321c2a119c541046513ce52d87a8882b27bc55e440581961052062c5cb157502fe062858a817b13cc55e40bb819e101205cc0bd017e02ec05c8a3290f722744b740b1818e02c2321c643157920861c888de81eb119c07a436d94060db20ddc82703751ab64128820848b2ac43d286ac847f33f4146823f10f635c4122888514f914ce0a28532911f29f412245338a660912442cd4310e5220e0e886f087ef2ad46a5802507ed21ee0058d43028920762a68537027d1f1e4b581f0864f2acc36f8ab30f820c9a25fc385097d1eb64a083528d1f1a3c558433788b20cdc0858a228f2b1adc45f417d82fa264c485475b8da61b8c3cd8ab087771adc1dd40078f7a001a29dca03140214ec559465795662804358824b02e9175e0b581e8875b23ec24785d703cd04de76b8edf0fd61ba414a8137046d0bb64a4891708210b9e27684eb13260eaa121c2ed04863c1a169c2d305ce1fd2149c509052509d63ae8274829b2aec55a837b097e0eb431883570299194e211875a809301240b9463d8c7a29fc2f140b1819a0e2405841578b02055c27684868a7713ac0c185ec8a4b20943e344738b6e03da143c28707d6194a105c825116e082a1d6c4730a76) (ReplayFast.packedGroup 6 0x254436b840b0f0a11341b187ff100a15fc0b887570d39005e0ad8abb008602fc12b85b706ee2ad400483c3010e119423187a5015e1d242338017102e182440880a9087a08ac4a4840b00ee2a8428c8829012e0e9c1cb86490c8e0f7421d878f0d0a1a0c34381f1085627f4085812482ff0e541ab86d70456029a05fc15b015e05fc0438abb08c20f0c0218ab50012256c3188825017e073c185417f9576010c043815b156a118c1b08097087a0ddc1f78a370be1056e0218ab5156205fa057cabd156a1574021822f05aa2aec0cd815b04a60ac204dc0af0135072e43c8b9310f904be1aa838c810f021c04f8abb156a0ddc2e440878c62010c55d8ab5010e0b540cd8742810f010c55d8ab50012021c4ad83c3104a072c185812f03c2212c0e7c42514fe1d240e788e7110e22240e0867312f6199a097c043156a05fc5584087810e2ad40218abb03361b0a043cabb0396021c45c88b7025e07ac3ab86a1042a13b42758842825f2aec5588ab5008604ba10acab500261cc2043cabb00862ad40e5874914fe0b5429a843d005a089455d8043104a2ad442581cb0e92021c00983770aae16dc49982150e61089655884eb00261cc20f5c8b914fe20bc0f542158f4a13b41738037062206b410a41eb8c621d2445c88b7067e1e2433c81e18db616aa052c0a504d1072e02182251575062e171833880872ad4329804282bf37ec70785d1145d053e701806a81fb112c07e41059292107c41186f881c72b843ac40dd86ee10e425a81eb1485010e55d8043156a10f41bb85c9081501d62b28292808718c43d38075157a29fc3a48437010e010c34c87b90a9a29345238a7f029d010e55a8075157a1d243d384370cf229fc0f080430c6224cc41280e301ba193c090815f039620e419e8a6314be0e1c082415f81c605dc55a82311575053e31883611266239c2db8825012e04841de8616820b145c4fc80a90ff1038e3188075157a1d2453f893306ee2ad455887a7086e08e40f08abb06562a6407181cb0b4a20e4531833f0aa20414054843d07fe0f741eb815f10161074501818a81c701d476b80e306ee025c0a78abd0e92021c20f8ade829f01d455e8749010e11e472d80431c8e35c463081d7153233f468284f309662ac43f48ce90b8629640fe8a7d06821dc47338e7d0ba2383c6fd8e031c2e28ac11d82f111ba29fc11f86b308a61c3c16180e30bfe2aec2758d4b156a0cac79e86311e2206ac2648eeb1dbe3bdc16c87250d8a1a543608f0908d225cc47d86cd029d062e2cf836e829f31d42d140e395762ac42758075157a1d2404384791cb6010c7238d7118c2075c54c8cfd1a0a13cc25987e919d2170c52c81fd14fa0d043b88e671cfa29fc11f86b308a61c3c55a87a7086e19e411c832b1c1e18c449985d10b5a0cd450e80e306ee16ec090814f104a24cc55e874914fe1e9c4ad81c1084a19d4185897b11122114291414f815210f43cb814f07ba062c72d82f1047628ac70b8e031bf60c3c20f8258831720e41798ed711ba2aec5588abd0e921e9c21b82391e7a1984054843d0f2e062c2cc8eeb0e423bdc7848f110d2908c6558808a831713ac15e408b88661ce203acabb09c1010e0218a99157a0dec3b78ab4808718c43d3882b01162af453f8749086e1a6430e88c7156a2aec3a4832b14fe18c41b0893311ce17e4271830106ee2494100865f0a16018422482e100ea0f8c44280431485022e55d850b0c62062c53f8749011608c455a418b9576164c230837b088a062c536482b95622aec0c186dc878b189406a83c4863b396c18e82071ccd1d1672d84790e1d081e37882070e89207e645868319111826054843d0c11206e17e8a0b02e9204621e841090031b0454e42479c1e174412347719c1e2a6c3b847f9861621f42268a828feb1a0c32747c586ee10f44d643d984760f62145cd5f051635723dfc0cf01a2157a3ddcabd12d61f123b8c5d1145113ce4f1829885730ae4480433d926213ca01fcabb067a00fa38ac5d5068107be282818303dd09b65588ce70e7609b21e1c063078618942908ab487872ad455d8377078610f422a85c9827a151a1e1c6790f4e1c5455e8749078605fc21b4423957a25ac3df43c3878617241bb8715157a1d2433c87a715621eec3b8842315511dc61e18ab106ee1dc23dfc3890f891eee0e086d904a91dc632e843d0c2a239c3b843c387862ad23d0c3450c450f0e21e806307851e4621c834f08a91c5638a8ab48ee325242084715957608744784521887a0f0a118c55d0a4208c4251446b88d61b5c27344bd9302262425e43c581ae20420f2c9e50b01047e031816b0e2a0792084c109023d0f0e17087e08683352c1a08ab4807f00fc55d4259878609641e2473f94b220b239cc4bf0e791b3e3608e508aa3154439f46b9927a221c42846ad9292108c01b402f8c6229fc017455182421ab2085c9b9021626ba1b3ca9b06cd084e7018212859729642a882ca868329641a0432b94fe0caa01fc50b007d1ab64de89bf09f222a4279453f88d214fc3df46798cd219e2109c6c90425065e55e886b032d1a0636b84a28cf310f411c80630fc22ad2311c3771449185e1cb87388b17043401b4557868a107c2a244e7957611843fc445b8cfa1efa1c0c9eb10a50856192821483972af44b5858a80332ad400c85568383))))) (q (q (q (ReplayFast.packedGroup 6 0xa144398cfb19ce170c69e8ab3156217f40138abf02be2aec2e88e0f1bf60514380870708a63b5c1bc87ab02062ac40598abb156a0de47888ab30da61eac5008eeb1c8e009463081d71a6a08f4142887319f6339c2e18d3d0bfa009c55f815f0b6e17447078dfb028a1c0438384531dae00bc532880906661edc7428c75023a10fc389871904aa3b5c55d8ab501660de40178e851c8e17447078dfb18c2075c69a823d028a0a1443987010e0e114c0128cfb19ce170c69e8ab3156217f40138abf02be0ccc3db8f111dd60b5c6a58a5310aa02fc727884b0c16166421242559ae2275c05f8e4f1316244450783c70d8e1b043ee84470eaa1092081ce5b08f208fc3e582c304aa11e4723884b020509566b8889f13ae3a1405f87dd1222393c5078e630e46240c76f8254820731840eb823d050a21cc67d8ce70b8634f45598ab10bfa009c55f815f0ba2383c6fd81450e021c1c229823f1dae1f2c16185b7088a08e43e08833102e352c0318a5310aa02fc7278e630812222c081444598c2075c11e828510e633ec67385c31a7a2acc55885fd004e2afc0af85d11c1e37ec0a287010e0e114c11f8ed70f960b0c3698a010d6210247318e4f017e21546a58a5282071cb4081440995623c443d585b71dae2a7c5078723058e09542348edf12063a14499863101ed047655886b50e5226c408e86aa878f3bac0178e851dae0db4270437995663bac6fd8e0f004a31840eb8d35047a0a144398cfb19ce170c69e8ab10bfa009c55f89f31c8e17440a287010e0e114c76b8ab71ae6275c05f8e031c9e094c72d8745063a11e44258e6305862a7c507872304aa3b7c14686c50c1a1b0212ac7eb04620a7c1178f110dd1094e55b82d70552012e0d181a50f6e0b5c25f82f70dae012c2688063106502ce55884450f562acc72385d11c1e37ec63081d71a6a08f40a2828510e61c04383845315762ad467d8ce70b8634f42fe8027004a2afc12a889f08b215241bc8e4719f6318467385c31a6a0a1469e8ab3156217f40138ab5004a17447078dfb03ae08f40a288730e021c1c2298abb157e111412a8d7113ae02fc72787ab08da10bc25f86d308b2057c2db80b30472094c2b3843d0c1622ec03287e084a70f1c55840b395621eac559889f1d0a35c436983cb19f6318467385c30bfa391c2e88e0f1bf6075c69a823d028a21cc380870708a6152476b8f111402092c059871313161c64488825704760a7c11786e91e12094c76f89030d8e1834360437981520ddc21e840b08221aec2a383a3029e052c26684868667202450085c50176134441486f480731a1c01c4255842e391c0af8ab11566095401784bf06ee10ac21e814f0b39095672d856708f21c3c3e582550f82215c4ef42559e22212c05386d30f560f2c22c85b70a923b5c1bb837910fe053c36b8333094610242e083ab062211dc24489df092e095474282d4878f053c36b86f506660f1c268444595622ad455d8ab3156e085c2db82d705522b4421cc1a3034a11642a482f7097e151c43f83090e4e126c254848915b61702059c43f01662254276848c886f391c36382451dae244450784790e260cf477f871913aa0db215ec71312061c6415e442b83c60de443f442588f20cf2142c1d7050910162ec88728673396c23c833887ff383c6fd89f3017e0fe21bac6c106e90db639182c704763bfc780829f098a0db411743f99c061d1418e82d487df398c1798903150e0b1a19cc70f06710bae54f82c305950ac66fd8e5b017e380c1c682af063a08fc175424384760ac2005c24300150c2e185829887c7294c2a5888e871b1744378437b8ba22ab21bac6c505190dbe7238903151239bc73883f50d8a0fe444186c086731c6419c436d81660cd21b3c4790e26262c175c2c305d50b8e11d82e285630ac411b433d8e26262c16a430b906e2172177c25705de0c2c09b42c78e460b1a15ecedf04d2094c3f5823b05790ce63e582ea852b0a54391825707963baa19ac9030dd23b7c3f5430b9dbe094a178ce0f0ba21c1a175c71f122208ec50782e3846e3c2415842d98f960b5638c891105971c7c50782c784763c2415ec29f05631ba411742939196233c353428d9cf20b62134c44f0e4109662278ef884af2374390425391ba3be2122ce691cfd08fe7338716828b12640a2423b9e7a1baa118cf3d0ddd08be79e85a08423025c31941bf92922454208400b84220a3444c8d050b86277469e81fd14fa27cc5148e671cfa244446e8ef71aa6275c7018e171456393c7318e7912023b7c7798f0b0b7228fc00581450e021a2c229870f0e321c8c14a82eb037e3da2115c41f0d590896267836d08a9033606480cc842b0ddc2ab40f381e62af20c5c565031501d6171807483d7074416541e18a1e2aea0e7c4610ab1030e2758aba8043030c122401b8042006a0acc965156d03fe3e081588197032c07f4195819211c20c9c62d03c103ee07d8ab4814f086c053417f90762aea0adc4f1058d053e22f8540818f031c202412586ce1dc2087c19314ed042e27b810e817f37ec0a740af92c20d8a043c7950da1020e31b867b06e9010e2d987f4802f2aec0438459010e2aec00b8ab50086118c0418194802f2aec043846508c62d44021815b015e1d24233819b07862ad400480bf06ee005c039817f112e252404b85f90c2a) (ReplayFast.packedGroup 6 0x11e4387826b156233a42e182711ae229f40af87cb04ea31d455a8d4b01ae02a46a986c1023a1b1405f8e4f153a398c07b8377156a159c0c4843d11560c7c35d83e507d2056c00982e5097e1d740b78023064a058405c827f0ad2129426c40f785e60a347758a870a7a03dc10e88f084eb06ec53f81c10ea22662138cab3001603641308631126620941358ab511da2ac2135c7ab0da616dc4f58473006e04cc3f887e484c31e845598c6103ae34d411e8145050a21cc69e800b01b2098423c853d1dd63a147238e0f1bf6174413487010e0e3c4472d84530e1e09c400580d9156a09aa138cd7114fa057c3e5891105e62ad46a580251aa6275c05f8e4f1cc6240c54382c70fb909ae10b8ab3140210f4462809d016623b422a850d12921884558886110521be416486d3077616442db85750ac611ca134ca0112d625f451189c1156a20243ca81bb00620e241d080870ac617d40ba82fd10c217142d9887911da257c4a78a670c3e29d427c84310e6a17ba06bcab5004a352c69a8c610c1a28343e9833708ae035c0f342618f4203640058ab304b32ad42b381bb06ee10f4054823104320624260893915620b5c3d586d30b6e1d2c1cc862905da0d6a12bc18904630ddc21e854708a908562b4827f09b5029e43f80a681b3036410a8aba829f096407bc26905c5036655d8ab7156a23b455a8ab7042e03640058ab3156223842db89eb156e0b5c412893302b20aac568888111e61c6c07b4137956223842db89eb104a24cc1b886a901ef0d6c315803681b32adc55a821702b202ce0f1812f10fd02761bb88108097079c19b40158cde2872005cabb002a087c4f88015156609ac3a987510016012c55d830f083e00f404e404b84d6012c0058ab10163152404a83bc8097002c0258aba813b280416f841f068a10cc3ae85f100820d1c20786d102162014446404b868a188a005ce4718c2075c69a823d050a21cc0a28d3d002a09ac41682cd05e2114c6a58d53156a00943a887531706152476b8ab302be06ec20786d115760004005802f067e396c23c87dd047e12fc3e58805058602740a984eb1062012c3ae8d711dd6275c50087cf017e02ec2438e4f0be2398c0118a9f0b32283c12b8f09046208dc1178f110dd102767238d3518c20a1469e81d7047a21cc00a826b105a057c005802f1cb611e43e58ed7028a0b341788453047e0b0c3a9875115661b4455a840f100a2aec3ee8d4b1aa6009467d8ab119ce17f42e18a5310aa02fc7278e63013a005413587531562002c49986310f5611cc1b082710c0e0bd455a8ab30a92087c04a82610ade16dc369802f03761d4419f8b83081e24944a68377038210f43688567135a000c09684810d1203643de8656813b3bac50080bb0811002e6308ab3002a09ac5c18753156a34d41428d3d03ae08f4439882d1c8e051416682f108a6057c0dd87510da2103c55d8e850016352c6a9804b1402201405d88ed004a35c44eb80bf1c9e20141808a011dd613ac0a984e10002087c2a48ed71e2212fc3ae83670b32008c2f88275090e05ac3e78a27135d012e172807880172acc69a8c61050a34f40eb823d10e60054135882d1c8e051416682f108a61d4c5c18ab11e22057c3a8840f15761b442708dfb156a00946a58d5319f6339c2e185fd14a6215474280bf1c9e280440280bb0ba23b5c707800b156634d463082851a7a075c11e8873002a09ac4168e47028a0b34178845303761d4c5c18ab11e22057c3a8840f15761b442708dfb156a00946a58d5319f6339c2e185fd14a6215474280bf1c9e201418085b70da61eac2e885491dae383c22c83cb06ce027455980bf1e222aec2708e851c1e37ec4f98ab50166012c25f814f0dae0a5204ecd71085e183463a86c1097e1b1c1228911013a0e2435f87e308f20b04389890309da1c6476f8269021a09640f38add026d002e77583671dfe3c0423489d513a6079c0058a01017e06ec3a98ab11e2216dc3d58751081e2aec36884e11d0a383c6fd89f30f0e02cc07b8349016220f442384290fa9002e6b8842f0c1a31d4360828f054610dc5448e5b1dbe11e4005409d9c8e057c05f8e4f0d8e09144888ed71cb61d1423c86c506de0272160c48708ba052c36b84dc852b10f422a426b9576085455d8015043e09ac106cab7056e0832135cab3156216dc55b8015043e2ad41bc82d702b22b4421c40b39c063b5c72d8745063a11e473187191222240c059419f8dda020c49e864a823b067c55a40b39dae3b7c12c87eb0dd208bc14a829e813b1c641774015802a2aea01ec38506fd005600a8345098d005600a8403156900565598ab501662aec2198015013a23b408e8433014e1d741bb801502a613ac2a480a9087a095444f801305921eac2898417009a096c01e83b1074e121421d83dd146a1fea12ac43d01520ddc05384330a92102c20883570dae15f42f889ab04ea0ec41d18a5d04d60f7208ec4330a9200bc19984bf0206119436b843d08a9040e3ae81bb0f2a0e244048a651402054c27587db090e13543e783570ac6021c2be82750bea03060b586ca813b029c081407982b613ac03c81890866054c2a484bf0eba05bc01184750aaa0274049825b0582030456a4103886606240b786d703c100562a48ab7042e005427d40b381663bac7238ab5004a31840eb8d35047a)) (q (ReplayFast.packedGroup 6 0x396c76b8eeb003231840eb8d35047a0a1443981451a7a20b416682f11a96354c0128f11157602cc7078cfb156623b40a984eb1ae223d44eb86d30dc61b7c3708a9b06f633a443585c30f7214b452580cb01662aec5598ab511da23d437186d302a610f41a28747001a18c42bc83210386086c1c8807b0109003600580b315762acc55a88ed11ea1b8c1a2874708ca1b4c36f82e9001a070c2bc80f10ac5032e6fd80bf128203c43a28e03063a1d9c2b182c30bf615cc0228659010631d403240c7816629fc55a8abb04a9030e55a8ab30f561b4c322821704e1019616580d7100100660598ab300322aec55a87c1047211b455a855d015203ec0b5821d071e10f445f88410c15006600c800b124e2ad40598ab30016006452780c30ace22ec2de81410f061f045bf8239087a2aec25384ad095627ec1ab88330c1627a403240c38032002c05985cb15661f0463a8abb124e396c06387831ae2030c55887a101ed031e55a8ab30166280400c800b149e07c445d816b0c6a0e4c551841d114e031c5bf898d0d221b42061c53d1dd602867078d3518c20a1469e81d7047a21cc4168d4b1aa62ad401289d71536051416682f106f62aec074823f1d0a3c4400587a108f203dc3e58ce9122201ac1f740198166028453f8019156a2aec2b388bb0b7a08c2032c0650941006600580b315661f0c3de8019014229d43b9877f01863bac7078d3518c20a1469e81d7047a21cc4168d4b1aa62ad401287831ae2275c54d8145059a0bc41bd8a7f1d0a3b5c3e08c751e222aec3ee80d30bbe226c3ca8a65101219ac074833d01ca2aec059800b156601ac67485b70e9a032c36840e581ca2ac2074ce0f15360e343d080be81cb23444c8406b9a6a31841428d3d1a96354c55a802513ae33ec55985c301ae38140358e510f421b02069ce851e222aec3d083fe818711a404186ed0c0224ec32640a1956602cc55a8abb00160a443ee85830142299411c8ab5015203ec0b087c10472268a050c23900162ad414880a901f605ac55d80b3087a006476b8ab316fe1f0450080a10f021dd410b88ed10ae02dc2c3850d15620014357872902ea18044c840a1956608e40058ab5052203ec0b588bf1dd62aec05987dd18c2075c69a823d050a21cc0a28d3d105a0b341788d4b1aa600947888d7113ae030c16487ab15620ddc050804c8187383c54d87c10472227c742860b0b320ac42f485ea81430ebc1ee40198166006453f8a750f061dcc3bf8d711566280455d800b01662ad43ee8e0f1a6a31841428d3d03ae08f4439882d004a352c6a98ab30f8231d440f80a110aa2a6c3df87df19f617543068e051c2e28ac1c68e85028a0b34178837b0b8a3b5c5bf87c31e22030c2d8890d038e05ac07588bb0ace3bac04180e90bbe1f541e8833d10521034728841f0d81030e55d800b01662ad43ee8e0f1a6a31841428d3d03ae08f4439882d004a352c6a98ab30f8231d440f80a110aa2a6c3df87df19f617543068e051c2e28ac1c68145059a0bc41bd85c51dae1ef43e18f11156233a41238e5101a6177c44d8a65103a030c19e8eeb08b2159c3ed849d1175034e7288ab50fba2acc06980d11dae2dfc72d831d047e398c0978eeb0ace22ec0b586af01ca1eb200cc0b315661f0455a8abb001600643c0877511da2ac42d881c70d06205a00ccab314020062074ce5b063a08fc16a40c393ea020c37682ad127606ba00ccd711c1e34d463082851a7a075c11e8873105a2ad40128d4b1aa62acc05987c118ea207c050885515361efc3ef8cfb0baa18347028e1714560e340a282cd05e20dec2e28003019e03443de8b7f0f8608e47888abb001610f405482910fba03ec2c1816b121a1abc5588ce901d21cdc07680c3048e072c22c85bd028215345228a4b0fb611d45648495003224ec2f6821b0322066447482f88397394476b8eeb04de396c18e823f1cc62a741618a0f0e4608ec11b822f0dd23c243f58f0111863b7c4d483f51206072c74242958ad609da0d7c891129e06ba148c56b0aba160a0a0c7c10472050431a8393087a02a445d80ad02c2182c31c8876851f2ad42b38271956a2acc21e80a904e2241a13fcab50c1509c60b5850d0a3909863a8875301e21b42129ce6305d5069655b82a505ae085c2b3843d133602dc054824d008e02b42aa828102c2176a0a7cedf029d04be38c8911141e1c8c16a823b1dfe3c0414f84c513aa08bc1f88334816f0b5c30540b3957602e400580b301ee2adc55882b7031a2ad410b82a681672adc55a82d71dae085c63081d71a6a08f414288731ae629f47078dfb13e614cc17885d1155a098423c800b1a7a33ec55980b3052e2ac467385fd0b860a4405f838d0e2602dc0d281a309a618343608e5113160b0c55b821705ae3c44054884b1dae3bac129843d0026396c1558545153a0acc15d8419073a0b2c2b284ba816f2adc10b815881672adc0f185490166027421e83b90766106409782a908aa0b3c16e83570dae1f5c2f8814b016e097a130cab708560aa416b8ab4823b13b42c040f78fe627ac38e400b8016100c55a400b9576002a06cca7f0c6223841d0877a80ff256c412807e8017002c05cc3770aad002e06c826114fe18c40058e471c1e34d463082851a7a075c11e8873028a33ec5598dfb0ba224cc412802f0e021c1c7888e5b08a6) (q (ReplayFast.packedGroup 6 0x4747758ed706ee2ad441682e1015204f43ee8609097e172434580d90e7217c4229815f06120bfc18980e70c162ad42a48a6102e6057407d83d307920ce41df80951d0902167238e4f0e2602140178e8506cd04760268813087a0ddc30885c91569040e23c8713003103d655885b70b15032e06580bf07b101ae092806a813331840eb82990616026467440ed8a62275a075c3770a922b143b58172818f2aec285819b018d039e2a4809307d60ddc1df40e59a6a31d4072400d9a6a009c00640e583a234f46a9828b13ad038640583d30bcd036630488cc814b0b6c052403d861e107c16f803d0be1034e11e81448073322c64481e70d0a00e2065c7230fd6090a035ce030f96385c4888a2b14d601aa059c2d702a202ca02bc34f00ad031e30d84a281870c4404b88cf077d02ce0f188cc810f1b4c0d082a880fb18bc043405d82ae1a3a026c04d1569015e2208454809b013455d80090015014e43f8158809b2ad455d8415009a2aec55a84610751013655a800b15762adc2888053156610bc558805d08ce02cc53f804d115a1f640e789570ea60672026cab7016629fc55d800b0a22014c559842f15620d3c21984eb02a61f042a483770036030c1648057009a096c2d4831702e6072403e8acf07621212061c00b1566014c55d842f15622adc0598511069e0ddc2e38a7f02b613ac3e085490732227c37186df0ea61ea426b833f033a141c48486630832287414182328167002c55d834f0143110422a405d8866054c5598ab70f8215243ad839905921e6c3ae825d1569015e16484eb02a6087c2e98205156a0c5c2aa4053956e2acc55d800b0a22014c36987ab07322ad411c84bf00ae17c40a840579566002c55d8053156e144436987ab07322ad402e823902a216dc25f8441069e1eac36985110a92164c46283770df623342be8a2108e6192c0a5809700ae097c2aa8005061a1fc408e848680af015c0968aae80bb2adc55a84bf08820d3c219875d0be6017422a8033012a06f4026405395762ac421984eb02a6002c55b8549069e1104050846708aa29fc55a84bf0eba17c426b817700ba014c2a780b314ca10d40e787d901ea1d4c1d088bd0a4e201c1888a39093d02ce462834f0a8610641bb815b09d612fc3ae85f10f52135c0a8850705a2036c1ed8ac68143002c55d8ab108661e6c3ae84bf1569021e3158300810b396c727831d04a501ee0c682b7054d01e61ea81e5159101ae38989030e32053a032c24512223b5c77584251dfe283c47f836c806b28a416c40199dae3bac4888a0f05e61c8c11d829f045e1ba43f58edf08f2240a005c00b156a2af42ae821d030d003655f83150535002e00580b315660984006401392be050a006c00d15762ad43ee400d80262acc55880b30f56003400581bb128216dc01a8300802700344b58ab515760034009801905ca01e200cc00b156602cc0dd84670f2a25e4180856302f201ec2b9401395762ad400982e500f1004e005806512822acc05981bb157613ac0a98ed70032383c69a8c61050a34f40eb823d10e620b46a58d53156a00944768d7113ae2a6c0a282cd05e20dec00684671dd6031c500897b12f20c0400988f510d6158c2fd8eff1e021b8c02289a713aa274c2e780e102e9019655d80b3068a13ac00c8ab511da00343b280c711e90066006896b156a2aec00c82e500f1006655a800b01662acc0dd800d08ce25ec4bc83010ac605e42b9807b001a25ec05989790ac6006455a8abb11da3b5c6fd8e0f1a6a31841428d3d03ae08f4439882d1a96354c55a80251ae2275c54d8145059a0bc41bd87451c0602fc18e82c31cb63bac55980b30f8231d43de8b7f0f863c440058cfb00d63a1453f889f053a04ac3d88ce9129a170c376806480d7383c63082851a7a354c4eb8a9b1bf6380c05f831d03ae08f44398145059a0bc41bd87451cb63bac1ff812f1dfe3c0473189d513a639440f3806a80f72aec47584d10b8a10cc2a4810280d71ccc3604019801a119c16f400d9576003455a87dc801b2acc00580b3157600642e5800d04b2002c0598abb0032172c3d04019803201ac55880b31576002c3d589410b6e00d455981bb156a03c406c817102f608c2035c00d156a2aec172807880273c441ff8e8514fe004c3b088f4801b2aec00580b3001a172c21e806b001600344938e5b0166172c29e8ab314023bac55a8abb11da35c40dd80f1014231d42e68625064e21ac0b887d10ae615ac332837715460d8a035cab101ee0d142f5400d801602cc0068ab3010a2acc00580b3001a226c5328a01144622fc35a858314f619ac522807b18ea2aec0fa8e850f2a177c76b8eeb003231840eb8d35047a0a1443981451a7a20b416682f11a96354c55a80251e22383c4768d7113ae2a6c1bd80e901e2021c2b1887b0ae60cec4758ce909a201ac2e284690679021655887ab128203c42db8035010d01ee4048a010b9a18944b083e110f2281c2c781390afe05d438280e6801b3b5c5598a011dd6006463081d71a6a08f41428873028a34f441682cd05e2352c6a98ab5004a3c4455d80b30016383c67d8e5b001a29fc53d8a751d0a031c5588ce70bfa1eac36986b10496170c29c8a5310aa2a6c1bd80e90e1e1f2c16a808309be11a2006cab31402006455a800b01660a440618ab10016160c5318ab50522) (ReplayFast.packedGroup 6 0x24cc55887b50b6e02d455b86270f922acc16b827d0686018c0c781130a3200b655887b50492254c41282fd0a4a0ed45b38803066205c4350858c80531a4c55a4001956a04e44998001005a2ac43da85b71576192404b8159054a00a417b8a1b119900b655d820c800300b455a812d157a04e400788ad156e189c02880011575014655a87ae805b2adc3208ab2801f2ad401680a90272003c4128933156e04b455e805115621ed42db80b500a62804470832d02e228b421e88050a1a266c05d887d0a3220fc1b9405395762ad43e48ab280a31a4c55a402d8272003c4128ab5025a2af44ad8693156200b455983f3028500b655d8ab70336267a007cab5027224cc55b812d157a050455887b50b6e052c0168b991576029400086490166078c3b1800f034624fa016c12d02722ad40a08abd1562052c55b89330f6a16dc0638abb065a014c054844905ae2af4317807d005a0cfc321856b00a1014e32480970b26014a063c0a90f9a2aca000c93315621ed42db80b5065a138c054844905ae18bc03e816d0fc204640b8888100c6146400087e3049221fc091809706fa237a052cabb156603e405280c680a72adc4a88052829724cc5588ab7102a025c55d859312a2014a028c44910ae014446d83d6828724cc3da85b7016a1b9a0a0cabb041904e655d8ab7156a056416b843d03461ddc155840b04a22a8201ac79f1035005670186c91dd63b5c74283f912e60ddc1f583de8007005472d8e8508f20ddc01a80030b6619c43cf83250ca2252440c412f82c61ff2096cabb0fba2ad200ac5ff002904ae21082bf09e904963ab859502e104766308e4f1ca2391c36080f7141a33a419b410b929224cc04e40df95620354068884913d6041a06cc18d01b1036e72d847903b103660d088f4818b3184142822d14b2322c64488fb0cfa114205ac5f9071502c636380de811b11e44c5408b88f21c4a03dc5bb0bb901d636b808d1541017e2db87ab0f32030c32440578e521aa436986fc809b0adc310404b80ae204c005404785921eac153403d807a2af4022804d140901065068075000a012a01fc509031500d676b84690abe00d201ec04d008a022c01f807b007a18f427b8abb068a1cc4232811c807b0134022803f157600f402081530a9213dc1878485068a107c08580b5018a142406d403f956216dc06c808b008a013455d834d09d20d1423381250c4a1eac03980b1007e03c429581c70e9a011c1d081710eae017c34e835f140615fc17e865f0cb625c2058c0451576049455880b10f41049602688131575036e0c184f702a600f42a4815b008216fc37981cd01b501ee55d8183018a24ac55b807b056e077c1ae407b95760d1455b807b101a1f5a06cc0d9008a013455d8465024a29fc08e41259576204c02640d9808a01341a6408b9576013402280d90302022c55a40d981b22aea08dc7531166195206cc04d008a046c09280d90f42011206ccab1016218c40788ab101b22ad2092c11b008a013453f834d1576119408ec34505d20d941ca411b809a204c55d40759a6a2ad46a5802500e9043676b82bc808b0114071804c81fb14142b080fc81f70ddc21e81e30b39012e6738c6104da012a03ac3e314190176039862514fe18740e0405591721452022cabb06ee0112023c6250f5601cc4c883a11595011621e804d156a01d405480471026189409e82e10a9212fc2a389f700aa054c0c184eb02b610cc04589750a86101c02d84190b76046c1418677008a192c04b834a80ab10f40268ab5027a151c4fb80471026017455e8ab10b6e109c33b8661050e03ec331865d0cee02a421e82e10dba128c50183630ffe10ec2bf83e7035a05cc02a811a81f7066c0d08262810b391c7278abd010a0cf453f8e8481cf20a4412840a80bb2ad43ee8aba808f2aec0238abd009a27c43b6805d0306139a02ec047009a017455887ab0b6e2af4230838313e21db4398843d0df6288455e8461070614a421e823513e21db411482270a6e0b9c18880c3079a0f241f2892d05a6181204ac7ab0b6e10f437d83cf1442030c1d5405d90262aea023cabb009a2ad40238ab10c12022a023c04d156a04f4170809501e2047440985b70f561d3402e88ed008e013440980fb0b6e1eac3a680f1021a23b4409847d074205dc0454047887a02a4304824d008e049202ec04d102616dc04a87ab0e9a2ad409e82e101e20474095804d012a2ad407388130b6e1eac3a680f1023a04340268813012a03c42db87ab0e9a2994404811d156a039c3ab8941132211cc09687510742103c0bb8193034e17940ba8549097e1ce414985f106122194084805c825b104c413819300c61482095c43d01521824126804701b1049609e8609049a10f440985b70f561d3417089910632071c23e84ef012e0c8c1d0840f154220840c9873d0be2018c181813b110903ee0c188130f56053410e846b1322028c1cd8994808f18b445783a106020a4402380fb02ba176a06cc13d0c12093440985b70f561d343ab89910632036404b8aa1104217c4398410d8c5a0e8420940e7902603c42db87ab0e9a1d5c09e8461029a264404b80d90e620d5c36b82fb0ad903664a084ed05ce04342c087ed06a5025604a8433009a2ad43048738812b37ec63081d71a6a034c11e8ce7053221cc3808d3d009a204c5588f111c8e)))) (q (q (ReplayFast.packedGroup 6 0x277a043c00100fa06ec0968abd000a01143a4801714ca004c0498087030613ac0d540878f2a2ad407989790602021c2004093957a1d243d38ab10b6e1b4c19680f3071225e418087b90ac617e45268a470f3a192449e80788123060c048818309d6058c555409188ca08943404087957a05e408d8467025d01f65598ab5087a0ddc2e4845480df339c5588c611dfe3c0426189d513a6079c28f806e80eb2af4196819680e70d3c050406d85b60adc34f406399d2318467d85c315660a6455880c514b231d41e28450804329244f38442800b0ddc23c812d157a00040108063002e2acc3c88f111c1e37ec63081d7000a33a414c84b3028a16bc38085d10e0e06ec67d85c30e922ad472d8ab11d0a23b46b88a7d13e62ab4387806d156a12fc1bb80a9087a159c0c4831f033209e43ae8023135901b6775853d12d60ff40368e03017e0c7448882f3001e27144a0860310d6234c3e883ed0ad62352036cab3140235c43d38d4b10da0d046a98d110fbe1f4c0628c75078a15dc37f886e80d3013c0ff820f0aaa024c09440638f22002c55a843d06ee172422a405184f62ad2010c001025a2af4010879104d22ad40028257156100866fd8c6103ae00146748299096605142d787011a962ad45588001025a2acc67e87930fd2170c775873f14b200843458d531c8e114c1bb806302be2024788806907861eec471836314060142034cd4b156a3a1469a88ed004a294c6b88855141a02fc3608e4f00bf02c402f4063869e028202dc4bf02d20b8449b840700b606d40f740538dae11640f084eb02a615244f4816f05ee1c9c249849080a3060c2e484a280432af4532896b149e226c09f400586ee10f400089eb0b6e0014176835900a100161bb843d000200143d5805713d60082028c377013e158c0bd807480971b544338709001500862db841101ce08aa002cc6103ae2acc67e830b096605146fd80211ae21c340008005002e34d44398a7d0d1634f472d8e85025a03dc723847908a61c3c025815f0f962444179805080972acc0258001000a005c55a8ab300c2142c0c182e1003612d43098135036606c4132404b800a396c63081d7156633f418584b3028a37ec0108d710e1a000400b8d3510e629f434580f71c8e114c23c870f1a7a3a14096804b02be1f2c48882f300a32acc7428ab51a961e4c0128d531dd6275c29e80bf1e22014a025ccfd18c2339c2e180051cb6075c559830b096605146fd80211ae21c3400080171a6a21cc53e868b01ee391c22984790e1e34f42db812d087a0ddc23c8e471566005c69a8e5b1d0a37ec55a8d4b0f260b84012801b1aa63bac191853d13ae3c4470182130f962444179800f138a16d4306804f0e761d040ff8091030a21c42ba40478ac616dc0398062800b011c1bb8ab319fa00846b8812d157a000455a879305c202a401f8eeb12d6299440480050306012c55e803101ee2acc4f587ab0b6e189403983a100c6032436c86a30dfa0e640fc866900621d5c03980af00a22552025cabd14ca2ad405483770bc204f42e4860902de17c4393853b01c1001609680011e2203dc7238c6103ae0c2c25981451bf61c3470785d10e0e114c2028a7d02be022c29e8d4b156a27ac7428ce7000a170c1948d351a7a354c07680bf1c9e023448882f3001e02c4360860d1a1e34440278209040603ac2108419050607ec563404795662ad4025834f0f2620240968abd14ca25ac000837713d61eac2db804701be18a43a988b30bea19ac17e854d101e025442888710bcd018e4b08abd02e20e243078779042219ac477854d07da030c1e089490755017e046808b12220bcc29e800e80a3280c2eb404b95660b840c1834f0a16169c0dc84d6800b2af400288b10f75011e018896b13d61eac2db85f70d46158c092840f10ea21a425e8a2280432acc000812d157a0b6c34f8021156603f4282800106ee10f4073809d020a108408582db0d3e066c07d817b0e9e05942b1824f03d2017a010c2b706ee10f4073809d020a27ac3d585b701f605ec2b1822b00da037a002c75f0042108a000cabb009601445588001007a2adc0598005001604dc0cd8046800b2ad455b80a7016601f4000803d00a22ac40258097126627ac2db812d157a0b5c05280a90c1605440d28ad1010e00143f781330aaa219c4268921129625ac397872b00d2224c031842c814f00040538813001501b60368702814f2ad455b804b00a22ac4059863b0c4e01f4000803d012e24cc4f585b7025a2af416b8159014a02a456880a702660dc43248011124225ac35180ef040102ce4098ab281570a3400740a5956e0b5c4998ab113d616dc0ac818f15a20aac28088f30c5e18ac23f409793d61f9c2cb408f973a18fa03ec04b000200f40288ab1025a2af455d807d00022aec0478001007a0144558804b15760ddc55b89eb0b360c4418d8813156604dc16482a703c621fa047c813001501f64b58a65101201f455e896b0b6e27ac41286b90b3622b449989c3130a023c5398a79124610c43d9803680fb235c4098ab280c7251c336404b8002012c55d4053938a003a028cab7056e2aec0c682a6805b0ae4014c91105e6003e54382c6800304b455e81391266003c55a800100522ac43da85b7016a02ac55d805108e6018c029802c80c72ad455d87c91565014e0c7815880a3) (ReplayFast.packedGroup 6 0x391c2db832d00ed001e00c843d06ee3a140028ed7008a01cc03e8001002604b455e8a7b14ea3c440018ab500ea3bac208842101ce06fc2e88e0f1bf631840eb8017050a12cc0a28cfb080a1c043838d4b08f2231472d8a01002a17447078dfb18c2075c14284b3028a1c04383812d157a00047888a7514f61e9c2db832d00ee391c229870f000e1b4c50087830f1e0b5c28686b100d6206a003cd7114fa057c3e582d50106001c396803a802b33a42e1801506ee10f407381bf118a28043c782d70a1a01ac01a8042802b35c453e89f3155a00746fd80cf0fbe02ec1a0880b017e005200ec01d0c4a31d40628d5310da380c05f83ff01d20c747808599020600e40278e630b461b3a00ece5b08f217447078dfb18c2075c0008017050a12cc0a28cfb080a1c043838a7d13e62ab43878ce90b86352c55a8377025a231402683ff05aa0d0443687cb009e00746a9815f064a018c72388d5003e18642b2806880a71e0c3c6850d0b1100ee2e2855a8033000c03e812d157a001400c80671a960004039807d037604b455e80190f2a0e2455a8eeb0f6e31d45328005000613ac0098f1114ea29ec2e88e0f008a1d2476b8e851bf631840eb803b19d20a6425985af028a1c043838333087e014c67d85c3018a20b46a989f3155a019400188ed156901966b8886d1c0602fc103806f1dae022c38c8001037604b455e8ab50f2a1edc63a8a01008a3184780853f0b3200e43148563009e168c18080f10d82391c72886c700c901be042843d06ee29540a9841111820272033c80914ca13ac500806703da054c1b4405390121edc27581830786014c21e80910b7623e40ea81c4809b1e9c041853f0b66171444585ef0e6a067a01dc00100e601f40dd812d157a00643ca8389156a3bac3db8c75000628040098f1114ea29ec2e88e0f000a01143a487a71dae3a1463081d70b6e17f403b8e47009a35c40298cfb050a10142458a7d0e0e057c2298333000e109472780bf068210f41bb85d501ce322c64481e70d0e19f4342803b0102206c388878a800f16dc3d38eff1e0227d4041846913a217fc32388a90ed2001a029c8090f6e28043d383c3087a02440bc83850146103c1998117037e146440d404d80020014022807300fa2ad450080130f1e0b5c199843d118a0ddc286806b01ce206a00cc003009a2ad2001c12d157a000400280450f4e01cc03e8ab10b6e0cb403b8e470bfa318437b84fd1e220064001801900fa00040968abd000a01145588ab506ee10f436987a708aa014c20840039dd6396c23c85d11c1e37ec63081d70966051467380450002005c67d85c314b207f4380870708a61c3c3d38ed71d0a04b455a8d4b0e7e27cc0af87cb05aa040c77f8f011cc6131472780bf00de31d43128002803304b455e8001000a01143d3807300fa2ac42db832d00ee391c63081d70dee12cc0a286d30bfa13f467380131e2229d453d85d11c1e3b5c7428dfb0f6e006463a8ab51a9616bc03c87011dd61c1c229808d156a021a046ccfb0b861cfc4f9815f01161c64046812d157a00040228ab50f6e28043c7843d118a0ddc085850d01ce010a046cd710682380c05f80851c9e3c0404680391222168c50786c10d8e0db2043c43d08aa0d5c1aa8738810318a42b18301081e1f8a03cc005079601cc03e87b718ea000402287a7025a2af40098a7b14ea13f455886d3003216dc19680771c8e31840eb86f7096605142fe8ce71e2217447078e851bf62ad46a585af00f201f40008ab100261b4c50087830f260a3a03cc7011ae21c1c53e845302be1e4c67d85c3068202fc727808d1222043436386c10ace168c13c83ac80ef03c43a686d080eb0ddc21e845901521aec22a8411074e0e941d189ab1541014e1bb843d08b20b9405485670d760e9c1d283a3154205f40b384b709620b444d18281085e020435e404d8312014a00ccab10b6e39bc738843f11fa241439685c5111617bc33f8078802704b455e8001000a01143a4807300fa004c026843d118a2ad41bb807513b60a240dd8629060201dc7238a8b18ea35c40528c61010e0a1467d8e851e2211e472d85d11c1e37ec63081d70966051420287010e0e29f44f98aad0e1e3bac76b815f0f960ce400c8eff1e02398c4e989d50986393c2c281e70e2a02fa024cab5087a0b5c05b8857009101de148839c80eb004c4768ab4808710f416b806b06ee045405b804300ee206c0d681a9064a10ec084406b878a116c08a404d80ea2af4532880909d628040dd874908b201ac55a818d009901ae4ed8629060203cc35b806b032901d655e8a65101213ac50081bb0e921e54079838908ce25e41808563080205e42fa818d0ffa0ccc0a4869701820da2035c4b91375004e03e807318c2021c1428cfb000206ec0968abd000a01143a48ed71d0a2ac42fe830700ea004c72385d11c1e37ec63081d70966051463a8ab119ce170c0f581fd0e021c1c2298e5b08f21c3c38c812d1e222ad46a5873f02be1f2c4888093156a11e472d83cb012a01ac6b8834081273bac19c8a0f00de032a009c1bb0026024a052cabd0ace116429787c5015210f41bb86bb07ca0fa417284590e920294054843d06ee1aec1f283e905ca11640c682b502560852052ca8b13b609fc144823905a2108406c821480a712fc029409d87660eda04ac56710ae)) (q (ReplayFast.packedGroup 6 0x4410b8ab48023187c3d1801104f62ad2008cab51402087c41a88c5037620940108abb1266087410d80130ad6298c52f896900220e1c1b5875d0afa01ec019401392d629fc1828007019a0cfa006cab70002085c55a4009957600345588009000a0004001821f15660cac55a8ab300c20b84009400d80120014000821f001a29fc3188933007a025c23e88b9104a0e044318924801b000410b8ab480132aec4098ab2800b00040028abd043a2ad2002c03d002a03dc5588005001a002c0048a4f1576000455a821b1642086436b8ab505c202a40c184eb09461cc40ee82670a3609da006cabb0f210026004803d1bf631840eb8d3501a608f400a80f719d20a6443987011a7a2ac42e88eeb1d0a000c0008ab319fa1fa42e18027001a1a2c00c803d15762acc00a80f71562060c36e40199c1e27cc5568dfb1c1e27cc29e8ab51a96085c10e802514a635c44eb8a0d1e22380c05f87450d820c740164015802a100c55a4015800a00f400e8f110012280400188c508f2396c72385d1002a383c63081d71a6a034c6fd80011576006c6b8870d0e0e114c387800b0a7a3bac742823d156a352c1fb8019043a2c8401282e114fa259c0af87cb0052271405f89d71aa634f414c809919d231d43d5810f00ae0eb40f3815d052a1fda00eccfd0031006e11080fa8033000c23c8e5b1c8e174400a8e0f1bf631840eb8d3501a608f4005830b10e61c0438384530e1e34f401e80090a7a3bac7428001156a352c4168217043a00946a9815f1ae2275c3e580bf138a3c44014401595761e42009c24104e60372004c00901c6002a004c00304f62ad2002c0050016204c55d400580022adc110822306a20ddc50f4003807a00140018001043e1c2c10e8ab480070004001821d1569000e01e800500122af400180130062005455d82690016000455a821904361b5c55d8183099611bc02d817e802b2ac42db87ab13d61b4c1b8804b13c20e62009c001156a086410d8abb0dae0282001c001007a087c4938abb1566004c0c187e900022ad410c821b0dae3c440048d7118c2075c69a823d07ee29f40128d4b19fa0c2c69e8d5313ae37ec70186c9002a02fc1c682e101a61c3434582af157a3a1401e8e471c9e25ac404800315762acc0c18ab50432086c36b832f0a0a24dc25040039dd6000c360860d0b8633a427584a3058a1e14398840704de08940db811e802731840eb8d3501a637ec0048d710e1a08f41fb8a7d0d162ad40128d4b156633f41858d3d1aa6275c70186c9055e005405f838d1e2200047428005007a087c5588ce701ee170c7238e4f002631d400c80e315650066775800300821b0200acab50002086410d83510141004e4048abd14ca25ac0188ab10b6e1eac4f58377008e1b6408084ae801300041108abb01f5001e55e808f0ca900160008ab7042e2ad2000c0011575000e723805e800300040018631025a2af453f8007008a1d2400289db12662ad40048001000604b40178abc8013002441280a9002610f42868017156a02545008042802729fc0094007800a0004001812d000e18c455e8a7f0e92276c55a8839005e10f41bb80a9015a0124009c0ff00fd001e0098c7518c2075c69a80d3047a001c0028001000618c40968abd14fe24cc6fd8ab51a960fdc47687011ae229f434580191c1e002c2e88825005e06ec4f982e1155a09ac788832319d210f4054879301ca3bac05f87450a7a082c1d080bd1c8e056c23c8377001e1b0406b82a1091e00542a9847a803300040018631025a2af453f8449000e2ad44768013000a24cc412802f037609ac028896b1402082c1d0889f059215c400c856b0f8e0334100401981520ddc25f801114861d7401181470055004e0008003025a2af40028007156a23b413a400f9ca2396c10987cb0025001e000800500062ac43d58136800b37ec0038e0f156600040968abd000600bc00b8c6103ae33f418584b31a6a21cc69e882d13e62ad40128d4b1aa600f44b5820b000a01b46b889d71c0602fc18e85d1028a1c043838aad0e8a0b8419187931dd61fa429e8e5b14fe0ddc23c815b003204b455e8001005e11e46b8853d1cb618c453f8c610bc601747238ce91e22393c2e1800e803331d400c856b0aa63c4400a857b0baa0474723800e8033056c55a80a915660b840c1803f090623543be859f07ca13fc1414015887a00fc47d848f026201c40b981f709fe139404d400f9cc6036c30682f306ea003a002cab5000204b455e8003005e005c01e88250c6224cc55880050f5627ac2b780f506ee10f417080a90db21b6c3cb80891081001e5598001000618c40968abd14fe0d3c0038749002e1a940aa40079566142c0008003025a2af455a8007030601640308135005e07dc0f98ab506ee00fc241855302b6006c56386e5024e0a1a009ca9d0d8a1b1c17980aa800f2ad401e8ab30002000c318812d15621eac2b7844900c20b84003802f1579001e00d80a9064604ec08880059562025c4f580010f5616dc318812d157a29fc4998825006e0154346400398c2075c00280450002006400b82850966051467d847900fa04b455e88c5087a396c00180731402004c78885d11c1e1e9c76b8e851bf62ad420280750e023bac383800701a203543e9846900a635c453e89f3155a1c3c1ff82d506821f2c2e1815f19d2) (q (ReplayFast.packedGroup 4 0x410e8ab480072aec0018001156a0d5c1aa857c80070014001802f013d000e0018001043a2ad2001cabd000e2ad40018005002e2acc54c8abb000210f404f850306ae15f2003c001042e2ad2002cab70002085c55a40038002000c55e821d1569000e00080070006001401e8001043e29fc1cf80bc800f2adc10b8ab48007001c0028009104a003400186311266000410f803d087a11e472d8e470ba2383c6fd8c6103ae34d4069823d04d633a414c88730e021c1c229870f1a7a002c55887e91e2206ec1bb8ab51a96038c4168217043a2c8401280a905c2354c7758d7104ea275c29e8a0118ea02fc009800f0ad60fec36082770c1a05740ed81d30541001e0068009001633f478880110fd200547758009000a00f4105853d000611e472d8e470ba2383c6fd8c6103ae34d4069823d00160c2c43987010e0e114c3878d3d001a29fc0108631104a24cc000821f156a352c4168217043a00946a98d7113ae02fc00786c10c1a170c67485b70f5627ac1cb869b08fa1ae42b78121117210b400340158012038c00540118012002c0028a7f007a18c44128933156216dc3d589eb012e0e0407a803708361d5c08388b9124a217c42c80e30839003655d80091026002a004c005001a29fc318803d001224cc0018001043e209413583771562) (ReplayFast.packedGroup 0 0x2ad4329800101722aea000c003157a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000a00000400000200000000400002008a000000020000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000a00000400000200000000400002008a000000020000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a00000400000200000000400002008a000000020000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 85, 87, 91, 101, 122, 157, 182, 205, 207, 231, 234] 0x4800000a00000400000200000000400002008a000000020000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
