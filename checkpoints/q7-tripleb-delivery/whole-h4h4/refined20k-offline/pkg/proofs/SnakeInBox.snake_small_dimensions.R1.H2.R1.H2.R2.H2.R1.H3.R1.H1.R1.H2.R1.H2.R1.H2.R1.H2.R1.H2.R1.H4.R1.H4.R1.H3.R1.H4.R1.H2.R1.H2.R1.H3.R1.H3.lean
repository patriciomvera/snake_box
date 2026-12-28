import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xc4581300)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xfb5ef25c)) (.fork (leaf 0x1fa3b4758e5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe05b924c)) (.fork (leaf 0x1d633c668cb) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x113e2026a)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x123816)) (.fork (leaf 0x1e62dc59893) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x106e06262)) (.fork (leaf 0x4f01e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xeb5cf252)) (.fork (leaf 0x1fa3746d8d5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x12163b272)) (leaf 0x11a804)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 21 4 (by decide))⟩,⟨(up h 118 [117, 114, 126] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,⟨(filled h 14 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 16 7 (by decide))⟩,⟨(up h 110 [109, 106, 126] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(inc h 32 3 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xcbd9031e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x130830)) (.fork (leaf 0x1ea3cc728d5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1288a0)) (.fork (leaf 0x1e636c6b8d3) (leaf 0x148860))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13783e)) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12589a)) (.fork (leaf 0x1822fc5d8af) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10de14266)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12c828)) (.fork (leaf 0x3d8770e71c431853066) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba2844e88d) (leaf 0x128e4a276)) (leaf 0xbcd722e2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 23 0 (by decide))⟩,⟨(up h 122 [121, 114, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(up h 105 [107, 109, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 0 (by decide))⟩,(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 19 0 (by decide))⟩,⟨(low h 115 [113, 119, 123, 99, 83, 51] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 78 [80, 70, 110] (by decide)),(inc h 34 4 (by decide))⟩,(prev h 3 5 (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xc7d8830e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfe5f525e)) (.fork (leaf 0x1de3ac678af) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe2dbe37a)) (.fork (leaf 0x1d636c6588b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13683c)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x124818)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10a60d418)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xeedd63aa)) (.fork (leaf 0x1be36c6789f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x125643274)) (leaf 0xb7d68236)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 3 (by decide))⟩,⟨(up h 119 [117, 103, 87] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 101 [109, 117, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 29 0 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 17 7 (by decide))⟩,⟨(up h 111 [109, 103, 79] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩,(inc h 2 2 (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x122814)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1035ff3fc)) (.fork (leaf 0x1fe3dc738d7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe7dc8250)) (.fork (leaf 0x1be36c698cb) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x13623445883) (leaf 0x1388c0)) (leaf 0x1be36c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xdd5b324a)) (.fork (leaf 0x1ca354628c3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x110619430)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x12d8aa)) (.fork (leaf 0x1d239c728a9) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x14227448821) (leaf 0x12ce52278)) (leaf 0xc0d7a2f2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 23 6 (by decide))⟩,⟨(up h 123 [127, 115, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 15 7 (by decide))⟩,⟨(up h 109 [111, 105, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 1 (by decide))⟩,(cycle h [101, 103, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 27 4 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 20 1 (by decide))⟩,⟨(up h 116 [115, 114, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 80 [78, 72, 16] (by decide)),(inc h 35 5 (by decide))⟩,(prev h 4 6 (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xc658523e)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfc5f13e0)) (.fork (leaf 0x1de3ac738cf) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12781e)) (.fork (leaf 0x1b63346588b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x114e2226a)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xd55a3246)) (.fork (leaf 0x1722dc5a839) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10960b264)) (.fork (leaf 0x2102202402803004) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xed5d3254)) (.fork (leaf 0x1c237c6d8cf) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1762744d893) (leaf 0x12363f272)) (leaf 0xb5d64234)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 21 6 (by decide))⟩,⟨(up h 119 [117, 115, 103] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,⟨(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 17 4 (by decide))⟩,⟨(up h 111 [112, 109, 103] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩,(inc h 1 5 (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xcdd94242)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1025fd3f8)) (.fork (leaf 0x1fa3d4728d5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe6dc6250)) (.fork (leaf 0x3d06c0d51a43104a054) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11b62f26e)) (leaf 0x1ea3cc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xdc5b124a)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x134838)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xf4de2258)) (.fork (leaf 0x3d8770e81ce388630a6) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13c848)) (leaf 0x11d88a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 8 4 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 23 4 (by decide))⟩,⟨(up h 122 [126, 114, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 15 5 (by decide))⟩,⟨(low h 106 [105, 108, 98, 122, 74, 42] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩,(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 19 5 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 99, 83] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩,(pinD h 4 1 (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc9d8c240)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xff5f73ec)) (.fork (leaf 0x3e87a0f31c434859072) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe3dc037e)) (.fork (leaf 0x1e635c6a8d3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x11762744c)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xd8daa248)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10c611266)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf0dda256)) (.fork (leaf 0x3d0760e51c431052064) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x126e46274)) (leaf 0xb9d6c236)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 22 5 (by decide))⟩,⟨(low h 121 [122, 125, 113, 105, 89, 57] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 14 6 (by decide))⟩,⟨(up h 105 [106, 107, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 3 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 18 4 (by decide))⟩,⟨(low h 114 [113, 118, 122, 98, 82, 50] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩,(inc h 2 6 (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd1d9c244)) (.fork (leaf 0x1e62d4598a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x105603262)) (.fork (leaf 0x5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe95cb252)) (.fork (leaf 0x3e86f0db1a43284d05a) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x11f637270)) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdf5b724c)) (.fork (leaf 0x1ce35c638c3) (leaf 0x14585a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x111e1c268)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf8dea25a)) (.fork (leaf 0x3e8770ec1d63885506a) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca)) (leaf 0xc2d7e23c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 24 3 (by decide))⟩,⟨(forced h 1 0 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 16 3 (by decide))⟩,⟨(low h 109 [111, 105, 101, 125, 77, 45] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 20 6 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 85, 53] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(inc h 5 3 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x11f80e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xfbdf025c)) (.fork (leaf 0x1da3ac728ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe0dba24c)) (.fork (leaf 0x1b6334658c3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd45a1246)) (.fork (leaf 0x1e62ec59893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1328b4)) (.fork (leaf 0x6a054) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12a8a4)) (.fork (leaf 0x1ba36c6a85d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x12263d272)) (leaf 0xb4d62234)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 21 5 (by decide))⟩,⟨(up h 118 [117, 114, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,⟨(filled h 41 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(up h 110 [109, 106, 46] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 5 (by decide))⟩,(inc h 1 3 (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x121892)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x101dfc260)) (.fork (leaf 0x1ea3cc72875) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe65c5250)) (.fork (leaf 0x1e636c698c3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x11a62d26e)) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xdbdb024a)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10e615266)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf3de0258)) (.fork (leaf 0x3d8770e81ce38853066) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x129e4c276)) (leaf 0xbdd742e6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 23 3 (by decide))⟩,⟨(up h 122 [121, 114, 58] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 105 [109, 97, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩,(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 19 3 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 83, 51] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 6 (by decide))⟩,(prev h 3 7 (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x120810)) (.fork (leaf 0x1d62ec578ab) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfedf63ea)) (.fork (leaf 0x1de39c678af) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe35bf37c)) (.fork (leaf 0x1be33c6384f) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x116e2626c)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd7da8248)) (.fork (leaf 0x1822f45d89d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ae0e41a)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12b8a6)) (.fork (leaf 0x1da3a4728c5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x125e44274)) (leaf 0xb8d6a236)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 22 4 (by decide))⟩,⟨(up h 119 [115, 103, 87] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 14 5 (by decide))⟩,⟨(up h 103 [99, 111, 39] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 25 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(up h 114 [116, 118, 98] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 5 (by decide))⟩,(inc h 2 4 (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xd0d9a244)) (.fork (leaf 0x1762d459893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x103e003fe)) (.fork (leaf 0x3f47d0f41d83705e07c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x129822)) (.fork (leaf 0x1b634c6585b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12681c)) (.fork (leaf 0x1ce33c648c7) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11161b268)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xf7de825a)) (.fork (leaf 0x3e8770eb1c43285506a) (leaf 0x14f86e))) (.fork (.fork (leaf 0x16a2b4528a3) (leaf 0x12de54278)) (leaf 0x11e80c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 23 7 (by decide))⟩,⟨(low h 126 [125, 122, 118, 110, 94, 62] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(up h 109 [105, 101, 45] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 20 4 (by decide))⟩,⟨(low h 117 [119, 113, 125, 101, 85, 53] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 7 (by decide))⟩,(pinD h 5 0 (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xc758723e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfcdf23e2)) (.fork (leaf 0x1de3ac7386f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe25bd24e)) (.fork (leaf 0x1b633c6588b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x11562326a)) (leaf 0xbe15c27847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd5da4346)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x109e0c264)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee5d5254)) (.fork (leaf 0x1fe37c6d8d7) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x13a8c4)) (leaf 0xb6d66234)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,⟨(up h 119 [117, 115, 55] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 101 [103, 109, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 7 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 10 6 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 111 [109, 107, 127] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩,(inc h 1 7 (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xced96242)) (.fork (leaf 0x1622bc54831) (leaf 0x140850))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x102dfe3fa)) (.fork (leaf 0x1ee3cc738d7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe75c7250)) (.fork (leaf 0x1c23646b8d5) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19226444809) (leaf 0x11c63126e)) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xdcdb224a)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10fe18268)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xf5de4258)) (.fork (leaf 0x1f23a4738e5) (leaf 0x14e86c))) (.fork (.fork (leaf 0x14227c4e821) (leaf 0x12be50278)) (leaf 0xbfd782ee)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 23 5 (by decide))⟩,⟨(up h 123 [121, 115, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 15 6 (by decide))⟩,⟨(up h 108 [107, 106, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩,(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 12 6 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 27 3 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 19 7 (by decide))⟩,⟨(up h 116 [115, 114, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 3 (by decide))⟩,(prev h 4 4 (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xcad8e240)) (.fork (leaf 0x1d62ec5588b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xffdf83ee)) (.fork (leaf 0x3e87b0f41e638869072) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe45c1380)) (.fork (leaf 0x1b635469853) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x11862926c)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd9dac248)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10ce12422)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf1ddc256)) (.fork (leaf 0x3d0760e81ca38862064) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b8c6)) (leaf 0xbbd702de)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 22 6 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 105, 57] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 14 7 (by decide))⟩,⟨(up h 105 [106, 109, 41] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 26 4 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 18 6 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 98, 50] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩,(prev h 3 3 (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xd259d338)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105e04406)) (.fork (leaf 0x7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea5cd252)) (.fork (leaf 0x3e86f0dc1b63284d05a) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x139842)) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdfdb824c)) (.fork (leaf 0x19e334658c3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13583a)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12e8ac)) (.fork (leaf 0x3e8770ec1d6388650aa) (leaf 0x150870))) (.fork (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a)) (leaf 0xc357f2fc)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,⟨(forced h 2 0 (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 16 5 (by decide))⟩,⟨(low h 109 [110, 111, 101, 125, 77, 45] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 0 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 21 1 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 101, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩,(prev h 5 4 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xc4d82302)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xfb5ef3dc)) (.fork (leaf 0x1da3ac728cd) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe05b9370)) (.fork (leaf 0x19e3346588b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x113e2043e)) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x123896)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x107607262)) (.fork (leaf 0x5d03a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12a824)) (.fork (leaf 0x1ba36c6a89d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x121e3c272)) (leaf 0xb4561234)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 21 4 (by decide))⟩,⟨(up h 118 [117, 114, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 101 [102, 103, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 4 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,⟨(filled h 28 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(up h 110 [109, 106, 78] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 4 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x121812)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1308b0)) (.fork (leaf 0x1ea3cc728b5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe5dc4250)) (.fork (leaf 0x1b635c69893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1378be)) (leaf 0x17e2ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xdb5af24a)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10de14426)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12c8a8)) (.fork (leaf 0x3b8740e71c431853066) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1ba2844e81d) (leaf 0x12964b276)) (leaf 0xbd5732e4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 23 1 (by decide))⟩,⟨(up h 122 [121, 114, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 15 3 (by decide))⟩,⟨(up h 105 [107, 109, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩,(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 19 1 (by decide))⟩,⟨(low h 115 [116, 113, 119, 99, 83, 51] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 78 [80, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩,(prev h 3 6 (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xc8589310)) (.fork (leaf 0x1762bc5588b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfedf625e)) (.fork (leaf 0x1fe3bc738af) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe35bf24e)) (.fork (leaf 0x1d636c6584b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1368bc)) (leaf 0xb215c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x124898)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10ae0e264)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12b826)) (.fork (leaf 0x1ea3b4748e5) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x125643484)) (leaf 0xb8569236)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 22 4 (by decide))⟩,⟨(up h 119 [115, 127, 87] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 101 [109, 117, 37] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(up h 114 [116, 118, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩,(inc h 2 3 (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x122894)) (.fork (leaf 0x1762d4598a3) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x103e00260)) (.fork (leaf 0x1ee39c6b8b7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe7dc838e)) (.fork (leaf 0x1b634c6589b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270)) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xdd5b3364)) (.fork (leaf 0x1ca35462845) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x110e1a268)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xf75e725a)) (.fork (leaf 0x1d239c72869) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x388590aa14c29051822) (leaf 0x12d653278)) (leaf 0xc157b2f4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 23 7 (by decide))⟩,⟨(up h 123 [115, 107, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 109 [105, 101, 77] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩,(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 20 3 (by decide))⟩,⟨(up h 116 [115, 114, 52] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 6 (by decide))⟩,(prev h 4 7 (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xc6d8623e)) (.fork (leaf 0x1762b4558a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfcdf225c)) (.fork (leaf 0x1de3ac738af) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12789e)) (.fork (leaf 0x1d636c678cb) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x114e22442)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd5da4246)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10960b414)) (.fork (leaf 0x610a212422843084) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xeddd4254)) (.fork (leaf 0x1be36c6b8cf) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x13a844)) (leaf 0xb6565234)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,⟨(up h 119 [117, 115, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 101 [103, 109, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 10 6 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,⟨(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 17 5 (by decide))⟩,⟨(up h 111 [109, 107, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩,(inc h 1 6 (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xce595242)) (.fork (leaf 0x1622bc56831) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x102dfe260)) (.fork (leaf 0x1ea3946a8b5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe6dc638a)) (.fork (leaf 0x3d06e0d81aa3484a054) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11be3026e)) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xdc5b1360)) (.fork (leaf 0x17e2ec5783f) (leaf 0x144858))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1348b8)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xf55e3258)) (.fork (leaf 0x1e23a4738e5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c8c8)) (leaf 0xbf57723a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 23 5 (by decide))⟩,⟨(up h 122 [114, 106, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 15 5 (by decide))⟩,⟨(low h 106 [105, 108, 110, 122, 74, 42] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩,(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 27 1 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 19 6 (by decide))⟩,⟨(up h 116 [115, 114, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩,(inc h 4 3 (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xca58d240)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xffdf825e)) (.fork (leaf 0x3e87b0f41e638859072) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe45c124e)) (.fork (leaf 0x1e636c6a8d3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x117e2826c)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xd95ab248)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ce12266)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf15db256)) (.fork (leaf 0x3d0740e51c431052064) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x13b846)) (leaf 0xba56d236)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 22 6 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 89, 57] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 14 7 (by decide))⟩,⟨(up h 105 [106, 109, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 4 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,⟨(low h 114 [113, 116, 122, 98, 82, 50] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(inc h 2 7 (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd1d9c336)) (.fork (leaf 0x1e62d459893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x105e04262)) (.fork (leaf 0x85) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe9dcc252)) (.fork (leaf 0x3e86e0db1a43284d05a) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x11fe38270)) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdf5b736c)) (.fork (leaf 0x1ce35c678c7) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x111e1c436)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf95eb25a)) (.fork (leaf 0x3e8770ec1d63886506a) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a)) (leaf 0xc357f23c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 24 4 (by decide))⟩,⟨(forced h 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 16 4 (by decide))⟩,⟨(low h 109 [110, 105, 101, 125, 77, 45] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 20 7 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 101, 53] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩,(inc h 5 4 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x11f88e)) (.fork (leaf 0x1762bc568ab) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfbdf03de)) (.fork (leaf 0x1e23bc758af) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe0dba372)) (.fork (leaf 0x1d636c668cb) (leaf 0x14d693524))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x114621440)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xd4da2246)) (.fork (leaf 0x1ea2f45a835) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x108e0a264)) (.fork (leaf 0x79072) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xecdd2254)) (.fork (leaf 0x1ba36c6689d) (leaf 0x14b866))) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x122e3e272)) (leaf 0xb5563234)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 21 5 (by decide))⟩,⟨(up h 119 [120, 117, 87] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 5 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,⟨(filled h 56 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 17 3 (by decide))⟩,⟨(up h 110 [109, 102, 78] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 6 (by decide))⟩,(inc h 1 4 (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xcd593242)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1025fd260)) (.fork (leaf 0x1ea3cc6a8b5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe65c5388)) (.fork (leaf 0x1e636c69893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11ae2e26e)) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xdbdb035e)) (.fork (leaf 0x17e2ec5789f) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615428)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xf45e1258)) (.fork (leaf 0x3d8770e81ce38863066) (leaf 0x168eca592))) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x12a64d276)) (leaf 0x11d80a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 8 3 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 23 4 (by decide))⟩,⟨(up h 122 [121, 106, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 15 4 (by decide))⟩,⟨(up h 105 [109, 121, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 4 (by decide))⟩,(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 19 4 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 99, 51] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 7 (by decide))⟩,(pinD h 4 0 (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x120890)) (.fork (leaf 0x1d62bc5588b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xff5f725e)) (.fork (leaf 0x3e87b0f31c434859072) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe3dc024e)) (.fork (leaf 0x1b635c6a8d3) (leaf 0x1478de))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11762726c)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xd85a9248)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1338b6)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf05d9256)) (.fork (leaf 0x1ea3a4728a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x126645274)) (leaf 0xb956b236)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 22 5 (by decide))⟩,⟨(low h 121 [123, 125, 113, 105, 89, 57] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 105 [106, 107, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 26 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 18 3 (by decide))⟩,⟨(up h 114 [116, 122, 82] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩,(inc h 2 5 (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xd159b244)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1318b2)) (.fork (leaf 0x3fc7d0f61dc3785f07e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1298a2)) (.fork (leaf 0x1b634c4d85b) (leaf 0x14a864))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x11ee36270)) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xdedb624c)) (.fork (leaf 0x1ce33c638c3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11161b434)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xf85e925a)) (.fork (leaf 0x3e8760eb1c43285506a) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d84a)) (leaf 0x11e88c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 24 1 (by decide))⟩,⟨(low h 127 [125, 123, 119, 111, 95, 63] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 109 [105, 77, 45] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 20 5 (by decide))⟩,⟨(low h 117 [118, 113, 125, 101, 85, 53] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(pinD h 5 1 (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xc758730c)) (.fork (leaf 0x1762bc558a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12f82e)) (.fork (leaf 0x1fe3bc758af) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe2dbe24e)) (.fork (leaf 0x1d636c658c3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x115623444)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xd65a5348)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10a60d264)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d53a8)) (.fork (leaf 0x1fe37c6d8cf) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x124e42274)) (leaf 0x11b806)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,⟨(up h 119 [117, 127, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 101 [97, 109, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 28 7 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 10 7 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 17 6 (by decide))⟩,⟨(up h 111 [109, 103, 127] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩,(pinD h 2 0 (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xcf597242)) (.fork (leaf 0x1622bc48831) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1035ff260)) (.fork (leaf 0x1ee3cc738b7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe75c738c)) (.fork (leaf 0x1f23646b8d5) (leaf 0x159eac292))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x138840)) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xdcdb2362)) (.fork (leaf 0x1ca334628c3) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x110619268)) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12d82a)) (.fork (leaf 0x1d239c728c9) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1422744c821) (leaf 0x12c651278)) (leaf 0xc05792f0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 23 6 (by decide))⟩,⟨(up h 123 [121, 115, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 15 6 (by decide))⟩,⟨(up h 108 [107, 106, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 0 (by decide))⟩,(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 4 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 20 0 (by decide))⟩,⟨(up h 116 [115, 114, 100] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 4 (by decide))⟩,(prev h 4 5 (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xcb58f240)) (.fork (leaf 0x1d62ec5582b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1005f93f0)) (.fork (leaf 0x3e87b0f41e6388690b2) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x128820)) (.fork (leaf 0x1b635c698c3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x118e2a26c)) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x12581a)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10d613266)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf25dd256)) (.fork (leaf 0x1ee3a4738c7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1422744d895) (leaf 0x128649276)) (leaf 0xbc5712e0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 22 7 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 105, 89] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 105 [107, 109, 97] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩,(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 26 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 7 (by decide))⟩,⟨(up h 115 [116, 123, 99] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩,(prev h 3 4 (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xd2d9e33a)) (.fork (leaf 0x1e62dc598a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x106605262)) (.fork (leaf 0x87) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xeadce252)) (.fork (leaf 0x3e86f0dc1b63484d05a) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1398c2)) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdfdb836e)) (.fork (leaf 0x1b633c668cb) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a)) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xfadee25c)) (.fork (leaf 0x1e23b4758e5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a)) (leaf 0xc3d802fe)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,⟨(forced h 2 1 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 16 6 (by decide))⟩,⟨(low h 109 [110, 111, 105, 125, 77, 45] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 101 [102, 103, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 21 3 (by decide))⟩,⟨(up h 118 [117, 120, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩,(prev h 5 5 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ee43dd87b10962127c259845f0f7e1dec23084a103be10ca3bdc439089a1dec230845f0942127c220844300be07941a0477b88b6112422c846f09021dec24b47d78fae11a43ed87c108f91f663ed87c10fb2120424c87c309651ebe3d584fa90eb143428588750f5e13f243ac7e3099a1fac3f9878f8f5613e23f1c7e30f1e1e2424c88750fb2120a3c7c4af0f12124c244848b095a12841bc849e8f1321d423f847d0f7e21de3ea846490eb1f543eb846a8fab1f5443a88770f121e3c43987bc90ef1e8c21b487590c2111a439c8730682101c0de840490e7101401984068f2f16bc3cb85b090e317a43ca85ea90df17dc14985f890db1a540b8869690d71bb40c186ee90d31c34429870a8fa31cac3cf872c90cf1ccc3d087348fb31f5c23787d910c21eec22547d78fae219c3d187d090cf218422447ab89de1eac1a1821f09e1219601d82c30689218e1a3881d102e0c5a430c4410092110a42fc49f094207c40f7878490bb0d1c18d831d054a207242dc0430f0521661a3831707660c6a3e2c1350f89215e17b83a505f521561a3832d062d214e192818f068d214605880b30efd213e045807b01460272426c17b02fa0d42425c171024121263ff810e908f03243c148458da60bcc36a4817854e205a420c2a51081210e38981990e29210614282ba907f072c15382ba907b0974126483b8a4e14ea41cc569019615aa416c2c7105920de10581f703e51e6e37e879b0dfd20d633581590cd920ce06f806a9063192c32c47998d421e64351482f86220bf2414c717105120b60e7827f057920ae0c2811e8f3b1e7439048298f3a1c7a413c2ed05d60d4a409c20503fe204a412c2a5103d208e10682f8904308cc0f9479d8e361e7438e481f848a090c3c0481d848208fc3c0481b84120bf240cc0d30685205e1528780902b03f407b877e9013040c40448138f1608e40fa81f290230c9c18c480f83fe0892406c15702a61e0a403c205100d202e18d8346901303fc3bf480783fe07ca402c2290742089a401c06d00de1e0a400c13b02721dfa3ffc12302521e0a3fec73b0e951ea63d485c88ff71ea42e347f98f5217123fbc7a90b851fd63d485c08f4f1e9c27647f38f4e13aa3f8c7a709d11fbe3d384e68fdb1e9c27247b38f66137a3f5c7b309b91fa63d984da8fcf1ecc26c47e58f66135a3d2c7a509811f8e3d284be8fc31e9425e47df8f4a12ea3eec7a509711f6e3e184b08fb31ec422d47d78f6211623eac7b108ad1f4e3d884548fa31ee421c47898f1210a23e7c789084d1e3e3c7841a8f5b1e3c20c47bd88161ef43d683fc8f9b1ef41fc47cb85760ec415f47c98682011c0b780648f8f0a8416582b88f8b04dc3bf477d8bb603bc2ee47a98b7a1e342df47a3886210cc0e0803f06891e9625a878b096d1ece269820309a91ebe261837d09891eae277809109e11e9e270879309c51ed60e8805b06851f06250849f06ee11d23bdc48900c2122a3e1c7c30936122424587b70f861eec3d8849b0ef6112c22d846d0f861ec43dc849b0ef61274240848308ea11a422c87c108911ede22f837508c11dee245848908820db422147c38f861dec3d8845d0f76113c3db843f0f1210bc3da87a70f561ebc3d987a50f461d243a383be8f471e8c1e647a58f4a0f6a3d9c7b307c91ebe3d783f28f571eac20147a78f4e104a3dac7b508411dee3d887bb0f721e243c7847108e6117c230845b089611342208443087610a420d877b0f5a1ea41fd83fd07ee0fac3be83e88ef7102c202840700c61dea3e1c7b10f761ee4242848708ea1efc236845b089a1f0621c843106d210ca3dfc47508be0dcc23047bd8f7a0f9c3c383e88f7b1ea41f5477b83ce0d023d8c4510f22114a3ddc7b90f6e10f23dcc7b90f761ec43d687a9081a103c20383fb07fa0fdc1f5877b07d11eee3c7841c8f731e2421547b78f6e1e3c3da841e8f6f1e24216478f882a1e3c20b478988461e2421247b58f4e1ec420847a78f561e9c20047ab8f5e1eac1f847af8f661ebc1f147b38f661ed43a3874507791ed63d183ca8f671e941ec47b18f4e1eb41ff47a78f561e9c1f747ab8f5e1eac1f047af8f5e1ec43a2874307751ec63d183c88f5f1e941eb47ad8f4e1ea41f647a78f561e9c1ef47ab8f561eb43a1874107711eb63d183c68f571e941ea47a98f4e0f743d487ab0e7e1cf41da47ab8f460f0a3d4c7a507a11e9e3d387a90e821cfc1db47a98f460f123d3c3d30f4b0cf41e747a386720f023d0c009073a002a3cfc0090736002a3cec0090732002a3cdc009072e002a3ccc009072a002a3cbc0090712002a3cac00506c6001a3c9c00506c2001a3c8c00506be001a3c7c00506ba001a3c6c00106b6000a3c5c00106b2000a3c4c00106ae000a3c3c00106aa000a3c2c33f06760d3a3c1c33d06720d323c0c33b067e0d2a3bfc339067a0d223bec1b100051dee0d780028ef3001c0d680048eef000c0d580008eeb000c0d480008ee7000c0d380008ee3000c0d280008edf000c0d180008edb000c0d080008ed703d4002476981e600123b3c0f100091d9604380048ec702140024761810600123afc03500091d76002801d000d1d6e002801b000d1d660028019000d1d5e0028017000d1d560028015000d1d4e000801300051d46000801100051d3e000800f00051d36000800d0005) (ReplayFast.packedGroup 6 0x22cc34387ac92531ab435849278d5a1aca492c1c9039a1e02491c1d3054e0ae2490c77f0f8a03ac0a347d78fae0d0a48fc8390ae9239e17f830106a51e163c288e704ea0b8a48ec0d5011e025a48dc8a5075a228a48cc4a103da127a48bc1970102031248ac125024e0d42488c79d0f7a20a4488491384fa0a0c3c0487586060bea3f0c7d30fc221d4483850e90eb1e3c43a47d3898601f4262486790ce00ac3e949118e521ff2487c87d09f924363c087af03aa06dc3d3490b82be056a430c02f004222623e0c6610ce11fae3f587c110c124263068620920f14840538522920b15142a649038a4208b4291490183760d0247fc8970f0123f6331867291f7172c47b85cc91f315342af48f784e603941a248f582fe00a408648f3836a1e9a478c213041e1e02477c08d0efd23b610a831105e923ae13788aa91d3064c0cc889091cf0bbc178878490d3029401388ae8fa30634429888a90d7083418282fc8fab02f405d877e9043035c03c8096902b0d1c190888a8f0f0b140b283448e9b0d0c1038257111d1f961a1821303ba1f6a45bc6b90d911e8e357868d0f4522e6337867a9177193c32f48bd8c62191245fc6090c3921c630486228f2f1e5c43847f78ade16023fac56f0b0d1fc62a4855a8fbb1f7429d48738a0214623bec5010a251ee643787b90c6521be437877d0c3d21be43788730fe21fd42e9486f90de182a439c8730fee22fc2cc487390e622f42c1487390e622ec2b8487390e622e42ae487390e622dc2a548738fba21cc29e47dd8f561f7429447ab8f561f9428a47ab8fda1eac281474f8e9e1d343c3802f102a007a3cac22d01561e523c5c20f0f1607fc0fc8820906f1e2c12188368fd71fac3ea48618fd6123c430886b094d1fb63f587ed0fa212423cdc79b10d12306460886891cb1b3c37048e38da21b7a470c6b50d89237e35a86c291bb1a143d648db8cd219da46cc6670ced235e325865a91ab18a431e48d38c5618f2468c62b0c7d233e3ef86148f5316343d448cd8b1e1ea2465c5670af123262b28578918f159c2bd47e38a86154a43ac8750a691f8643a85328fab123c3f647eb8fd61f5423347eb88c611ea3fec7230ff91fce3918726918b231428e478f918a146a43ac8c510ea147a3f7c7ef0a092316462878f0fe61fac3f087e3099d23163f7850891871fbc28347fd8e4a1ff23cec7190f3921a638488688f7b1c1c3de479b8dd61e6a460c6e90f351f3637387cc90db1b943e647ad8d261eb23e7c6910f9d1e66347879910da1a6a3ccc7990d4d1ee630d877d90de181a3efc5d90fbd1f9e2eb87e68fd317543f448718ba21fc2437c7f510de21c42e7877d0bbd21c643885ec90df21bc2fd47a98b3e1ea23fdc59d0ff51fe62cd87f88f2f165c3fb47f5917e1fd43cb85950f7216923cbc7970b6522fe2bf88bd8ada22ee2ac88b98a8e22de29c88738a4a1f7628887e58f5613fa3f6c4a510c11eae43587ab0fda1f9426384a30fb91eae3d584f290d712343e8c46308ed1f4e1fb87d290cf0fd43e947fd8ffa219c3e8873090cf219c39c47fd8ffa21ac3e8872e90d7219c39b479b8f361bec43586f28f371e6c38147cd8f9a1be443586f08f9b1e6c38047ad8f5a21b434f47ad8f321aaa3e7c7cf10da1a723e7c7990d511e8e3d1886d0d311e8e3cc86a48fbf1f7c3d1877d0bcd1e8e43885f48fbf21bc30147e78fce1f7c3be85e48fbf21c42f947e790de18023f4c7e90fce1df42f147e790e217c23f4c86f0bfd1fc63f887e90efa17823f4c8710bdd1fc643785fc8f531ea43f887b90b591fc63cb85ba8ff71fec3f887b90b551fc63cb85b88ff31fe43f887b90b511fc63cb85b68fef1fdc3f887b90b4d1fc63cb85b48fdf1fbc3f887e109961fa23f7c7ab09ed218643087ef0fce1f7c26448618f5613d23e9c7d310c21e8c3e787ad0f9a21ca45ac1f90472225a459c68b0d1222cc34481650d1522ce162834491630d0c13387d8900f1e2c40348af81320dec04d47918f22012a456c13d068922ae3c6826c8f3f1e7c0cf48a984a20d0a453c24d06852296154834491470aac1a248a1827e0d1244fc141068922760a283449137050c1a248998f0e007a44bc78b03e522563cf833491270c6c1a347a18f420cda448c317068d223e1298342911b0c741a3488b86320d1a444c0670681221e0328340910b07a41a047b783d60d0243bc24f06851f6e12583428fc31f843ed84a90f82127c25084ab03da0d04245848f08f221dc22f87b508c11e2622f81d908c11f6e3ed8789091612243db878909121f6c442887708f6118c3e988610f461f3c3d688730f9a0fd41b283f68f6f11d423c87b710ed221622f805308c1220e1a1824d074609423e5c2c3039e1f2a440c10502121dfa43fc05900ae1dfa43ec5210456148a43dc069068121e618582f9075e0bd2439c87308111e263c4849290d321a438847bd90d21c3a3edc78909291e8e3d1843490c32184222477b811a024c3e2475f804e1d7c08747bf8dea0c3437b47b18c5a04ac31747bb8ad209242b54769821a1da40874795845e02b43c287950f051ee62d187b30b411f0e2ba85770ad215ac2af83870aad1f5e133824a8fb3075c12547a5855e0ab41a947b384d603741a147a78f0e06ca3d7c21704221e0243ac8750f5e1e9c3d987e309a21e943ec87d70f86)) (q (ReplayFast.packedGroup 6 0x1f9a3d4c7a90fcd233e3d488ce9087210c3f949b7936e235a4efc9b70cad26ee4db86548f1f1e3c4dd48e191c226ea3fdc58b0ff526e629689b8921b258448647d98fb20d0a454c8a9068520a641483428e9b1d341a14899820222624eec07b01292266044889893b700ec3c8482784be095441347a186621e823fac5730fe91f3e0578342916b07fc45a47c18f821f3a4b5c96b137126f631b89bc93b3098c4a94797894201dc24f49c7938e0d023fbc7f70f2d221e443834093af0bbc13a82e6927f05b449f47ff8ad215ac06780cd0ffd275614582f48fb309943ec48fb91f61b323fbc83b0fed25de30286190f6225da4e9c7930f0527462c487fa939f1b4c17986d4939b008c42848a984620964454498d851626324e5c52b1371230e09188c28f2b1e5429149c98c6a26f24e3c0df0f9127161c180c4938708f44a9483b90761fc24e0c12d10b7203442d48e791ce0be24dfc635137a19423cec023115d216e0a8814d01ce216a45ec18305f11eae145898c8f131ecc1318383008e0312443c047110d20a613387d7074e21da49ec32d127925de45f897693330a1c17e47a184d21e824a5c9611295225e11f81fd112d24661a18919133124463e689108f7b1ef441449a7934e1e243d5497792ee22f246bc97711ad20c64bb88308fd71e243f5483b934e20ea3f1c9a70fc51f864d387e10a861552421c8430f3920a64218828937b25dc32349bb934e15024dcc9a70a7d26de4bb8648905f08541818281105d1d3e16181cf057521fe3bf887f00461d3a3dcc02300b21d3a44cc0231131219e4d389770f12219c45e87a30f712446421879b122126d603e82da93670c1410682f6936320341a249af864200f41a249ad868e0a6c40a48c585a20a2c15e47f58fea23124d5c38f021526a618182f68f6f0d0416887b68f471e8c30c49a7816e14da48fc5570ac2247a4d2c027025225224d1c9450d992686015810c90f3085443c48ef812623ba4cfc7f70f2d22e645d88b88f6b053c1b78150929b1e044a688aa8fdb1fb43c4c45f08c21e243da8340933b24a43124919846608d43c047ed8fda1fac48c848a933703b40cb892a93330d0c12c8882932f0d0c11b8882932b011c4c74993918a15cc2c24991825e1dfa4c6c8ed1319263e0a383930291263605783429317262c44847f984020ba2462c8c50ff11e5e46287968ff723143fd48cd918a23323d4c8c50f51219e46288668f7323143dc47df865e1f7a4c5c3a91119226e1a28783101a038c44d4989842a099c113498782c60d1244cc059005a22624c2c133053a0d12482c343041e22c2408c347053620423ddc347054222423e1c5750f861eec48249838f0e05840b182bb05360d123a6c2310e9926063b78773040a07dc0fe88fe92ff08e411d878092fb061c018811c92f70d1c3f48890924f249c1a348c58b2603642c848e191c223144bc8516918b231429749798a42148c1c0850e92ef190c3208133053a0d12479c1cd11e525d64298321113d25ce4298189112525c61a1821512a525be01e80d70706030a4b6c28706160c0c17e4861812621824b5c4fd10e614ac29689070a1e1df240cc34300aa03541a183851031228e1a282c5114525a60de803306811f7e100830b05c11fa6099829b0689249e14d8926918f0d1444d836b1139207614782911039206e185881a924f0c8449348cb9196231c2b4856b0ac20e1c2ab47c58ea21d4c3e280e902d6051a493c34711160eac44647ad8f5a249a46fc7ad11bd1fe63fc87e88f1f1e3c29748e1918a14c2493c92711c123ee49386c08f331e64337867e8fcf1f9c47d87df0c2d259e3f3861292531f9c30847998f3224a23e7c6830f9d25963da81c706811dc63b8876d05221eba430c04f10c1258e1a383210631246e48d834490e71f4c439496185220a3c3c0495f865a22323eec6810f9d1e7e0c0879e916722cc46f47ab8f561f7441d89070a1d2576184886a92b719c4494867d0f312566250849f00ea24641a0495785160b4415c4895865222523d1c62d072218ba45cc8b90f4522161a082d11109255604f83670139254e1a187db073e223a4a8c21106160be23d7c30b0f5e0bd24a7c32305b9211e06388468f4b0c1c18787a4929b0a7c151878092970a6c16182ba929304441c5810e928f0134027877e8ebf1da43af8782928b249c35f493b811a24ea420c84105760a2440f494381c61e0a444c38b113d221e4438371111125060a6838d029520ae018882a927f011c0a6493b82fe24ea49ec237064e0c7a49dc029012d212607d88489273058c47a4937850a23aa49ac291051e207a3a6c74d068524ce196831e8e9b098c3a64931865e2242497c12d00aa05ac485492d8a42148c05580ad0f0524ae0b78047028d230604b8763013121761a3832f10b921be13f82c70579230e07181148f6f06ec3db48dd8686073c44148b3916623723d1c6ad11661e8a3ccc8b30f311f4e3e988c28f2f23ec3cb47e991f61fa23f3c8fb0fcd233e47d88ce8f1f1f4c3c747ef8fa61fba462c7d31189219e3e988fb10ce21ba3dcc8670fa623ec3dc86448fbb1f4c43387dc8f571f4c43387aa8fdb1f4c43387ec8fd71f4c43387ea8fc71f843f147bf8f7e23023cdc7bf0f351f363df87cc90db1efc43648e18d5a238246fc6ad11bd1f3e45987ce8f5b) (ReplayFast.packedGroup 6 0x12840f8849e912b096c1808894937b26f43284a2f945e1d52499c2371265277e4e489de8f2b27943ca47ef8c1a1fbc4dd47f78aae20e43fb4a0194020d0a3cac7b10fe520a61a181d7105121c63078870932304c44c84959934e20ec4ac879490d3022c0bf88688f47090c1228a3090fb1fb443e84fc932b03b40cb816f13291fae28787ea93771fcc4dd87a30c4120ce1a080450062200c02688328f930d0401787c88eeb1dcc3ba82451249245e0238383122d1fb63f689cb137225e43be47f590761fd2500c1cf132d1d5e0b5875701ce28023edc2150fb51fae3f58517137221f427e88d68fc71f8c51e47a98fc21fc4465891f0f511dde3bb876e937718ec4dd49df8c76277a4dbc63b136d259e4b388d08fdf259c3134929925223423c7c78f0a9d21ce3c7855091c323842a747f191c215423f0c8e10fc1269e4d387f08fdb1fb443947d38fda1f4a502ca050689270e10a89c2925f041c4974985854226123aac2a10ea922b619088ac8f0f05843c34a0f941e0d1a48cc9190685262e4c5834691e70a0c4794a3d919628f23d4c9d10f5128f651e87a893ab08544ea47eb8fd61f4a467c0af0afa233c3f787e114922324465854f0a8a1d341a1826511511d3624587eb0e9a25aa3f7c34311c21fbc3e984fd0fd6081c24582670386097443b4a2b8aae20e45154a4b80da00e402e48c98aae1f8441c88c894931f842a888ca948f200c02e494b8486252a45fc96105f924860588920901f083c133880e9387098c4e1483783fe20da3dac07b0f06200c3da49c7868200c44e349e381c605fc4f149db8192055c4ed48eb84fe0a9447547e98fd20d1a4dec9c9137a1e8c45f479f82ce036c3cf4a4580b20d02497c19d125d290e1a1821104861f5a43dc34102da21ea520c6190f62235251fc06f0f6b009402e4a3b815e28324c2c985053628ec3da48b191620d0a43ec50f10fa28ca51ec7c313a1248e1688922907f0b1c41f4a05901a28143c14a3b82a60d1245eca13042a22f451189a49473085418582fc946f0a4c0c1817310ad266610889988ea31d443ea48d3842a25b24a6c2791299234646888d30f46189251ac031030a04723a8c16f008e03a43a8477d8fda1df24e9c0e1127122f61858215117922c610a88b08f2f25643cb89d310bd28ce28b89ca9463258450b4a2f864628824bdc199031625ea516c7b304c60312486c1e11219275618889d4945715842ba49ab860626aa514c30b05c928060968a00944f0a444fb482581c223d23c3c163068a1e1c14d82be915b214c4d788ac8eab010c3aa47f986161fe243ac28710e9216e4d2885a90470c14411497390a625cc412888c944b0c0c4cc4a23852603ec17a4a218332064c44949ab8052060c4d5495f92be0d1a50fc18302fe0be2435c30b10d526ae4d58a1e9423048c5084a1f830600a408648ed851623b250ec34704861eea50dc347048a27ca4e0c16b138128660cc897291130d144068888942f085450ac30b05e9240602480470682099c0eb890092271e0448988f2942705fc07d89a48fbf03bc07687de907b0d0c106883c93530a1c4d44a1181c6044a507c29b12c528361a180b7042a22c2490c1971241282e13387b30f91282614782fa91ff0c2c17c49d78612275a3b4c17f00521da24bec16f01da25f244fc345025a227a4afc32d12be0ea444849db8086276a450c2151141250610488a090df073c167886e901f06ec18a880e920b241440b49b181de09ec3da48b9902e0d1a433c86711711d563ac87550fd20a6c4d889409147228c47b810c934303ec4d0476f8ede23fa3c7c78f0a4223843f784fd06fe148a4ecc9d9068524964928342913f227c1a24a07816a0d1a479c21311e5279e0bf89e68f430c4c3d0493d853224f24ffc9ff06851e4601c879090c304244304a05807622224afc95f068d280e3ae8759125920860148820918f0d140718153118d27c640b89f08ecf0d140a988c70ece053a500c80d0f69218e1a3832f10c527d64fa834693df27bc1a348ff83fe23fc16b82e492231b5c382891090330d0c0ce88189387270c1a1494982fe2522454c8a9068527fe43b83a70fb5227e01d8157113d201e0fb88069003214c0c688928ea31d4c3a888010326051a4fec17102da0af24fdc34100e605a443d4943862a0b82432c0e3022d22763c38345101a222444e886512851dfe10d821d102d1f2e14d87ca910322043bf493386460a8449948ff83fe23fa450c30b05f122261a2888911411f0e2a6891f0ac61f0a3c8c157008201b43c849d991e227624fcc3470536222a475c27711d527de1a38817111524c61a3823d126127d611e889093e70d1c15088548f770d1c19687ba912b0b0444a48a7868e0a6c45349f1903e23a24f7c81f111520c641888d88eff21843bf49ed868e08dc408486b92c221aa453c347046e0c9c445492584ba249445349eb860a0b62443c3410062037c443495d85162572443c34102de221a4f4c1d711891fee2b987fa93cf060c17d48a9838622a23fec639136d221615b87da92032404442484390861ff2479c1b911e520661a1808f103127964b3862491ff23c447f4937926e1e024f1c8c10f0527861a1823704b2237246bc7eb0ef91fce31c89ba8fcf19943394919839e0a4414789188f2b1e5429049818eee08fc4c048cd919a))) (q (q (ReplayFast.packedGroup 6 0x19323f1c9f913c21ec430c80af0afa11d4287890710fa22c44e385450f8627442ab88f91072264c4f289f711a6181448489df11fa197441a87e311aa1ff405a89950d8e1eb442247578eae04b41a38a03138224b4406803b12e927261a389bf139219344bb8321129627043fb484185860a6c50788410c0927de05783429133226442849f9868a02d41a38321016e27e2458c0af068202dc458476d868e1db411d89f690270c2c104834710260c8c182881b117e08ec51349e1815e0d0c05a834713c224c415382a5047a27624f0c0af0686257405b89e10f7e05fc0578343039e1f2c42780d911051f2e3e5804713c2037c4cf83450f7e022c0bf80b5068e23744bd80b1138a2644050879c91bb02bc46e87bf13c221a44cf87cb008e245c06f808b02fe0d0c3e48315068a203405a8347015e0d0c0e781991432202c44e828d0fca27f411089b08f93271405087c9017e030444447cb815e28341a0499f816a02dc50749e1816e02bc1a180b5068e27844cf87cb068a203c4ca86c708ea1f4c2a288e114561f842be89d1119a20e42ab84fd0fda23e44c989670cba193441a88310cf2240418a81cf1106216c18a827f10de20b4475883f05920a54489882703fe0b8a42dc60510b61fbc3c9875d1406031c506848b1076128424f89bb0f2e07bc3c289d712e2080c0cc8a2c90b702bc1a180b5068e05bc1a28901062a22f442d897b14322614474485b82de1efc07d817f10b6263c0978119139a2522407c0b5068e02bc1a1899f0682203c1338956933f267c4cd80b5016e283a4cdc0b7068a05743df80b5068e02bc4cd834312020c540bf81cf016221fc3c680e10f8a0664474877310160ad447881b911e626843d3487f816621fc3df499f815e28341a0483b88ea21f447c89930a1e02d432e84fd1076267c438866111961f743d6895b11f6219c46c88e50f361ef4421491191fa19843e08910938f02d44f083469383280c4e08199138d24464ad884591f61adc42289108f7b1ef43e686b7116d255e1a081c50516255c46287b712460a944864907920e21ca3dfc7bf016a0d1c3bf89f3103a090411f88568eff1dfc05a87bf124e0d144ca8a088eff02d43df8341015e1dfa504c347065e08043b88a0914520b4c42e4a098ee20c2c504895110c51efe3df80b5068d1efe3df82a110a91efe05a87bf125225042a2855712fe23e441c84750fa6238451587fb131a18643d887cf015e15f44c98879016e26b243cc9e50c9a1fcc47e87c1137e242443c86049283250447688750c0923b647687b108ea1f4c3df854511c228ac3f088390aae13f43f688f90ff6233452080b50c3221b449488350cba26743fe87ad11fa1fcc32680b7135923b647687ce90db21b441180b5122e1b1c4a24875861621d2411c823016a0d1c1a080af1299252e1a3894b1359208e0578342929b24d450b4929868a02d405b89ac92ff11d43f6897f09f921b643688d310da085423a87d30f7e15144708a2b0fc220e42ab887d11f21fec46687b10616143c3028929129a02d41a38823142e272c51184fd03061df44d28a4513aa0a44147865d0c32207c41a899d141e1ff4326885911fa1adc46f87f9132a1b1c405894503321f743e08679137e27044848a030fe91fe643680b5068e285c1a080af12691e8616687a0929b21b41a280b5068e0c8450b8291051e0a6c4f7486d815e0d0a3dfc7bf10da02e448c8a1690af0ccc3b887af10ae253413c82d50ff122ce45987dd1345216e0b7892b0236216a4bfc30b12fd21b63df80b906851efe1a38771064622d405b89f6937b0a9415382b50f5d26164c28a0490e321c44de49458d6e21144d1c9a3128a1efc4368a328f4b0abc15687a511cd26de41a89b6920f1f4c483887c8f371b743cd47cd8dba1f32436c6db10d9236635e86ca8f7f1b8c3df47fd8ffa23624dbc9b711b527264e486529237246c451478980fe1e2243fc8ef016621fa451c8a31149252e0e782451295266e4cd813702de011c3bd48fd8cba20d447e480b901622443bb88168ee71dcc3b689f094730c0c51c4a2f868e0c8c517888a916b084445a49c7816e202a3e0c65d106a1f024b2c965038a271a3f3c8350fcd1dfe1a18347065e27d43bf823d0fb1215605b80b510a920f605b80af107926160738984926b0d0c49a88b08fc323843f0477b8ef61ee449047c981b2097404e48598f621fca4a9c0b712a621643e2483b8a1e11d427e877d1075291650d8a17143a25824a9c215016e21444a987b304ce29143e4490f8f120d0241dc83b121e240a42cc19903262162481c475120620ea4d8c9b11285240e48189a712b21de442f497f860a082417c487d8fa621f24ccc30b068e0c8c181896d1332085c40b89f7047625fc49b826f068e253c19182df1119244636d86bb0d9625144884a37946e042a4f5c8f703f60c8c4f5495f868e0a844af4a338f7a210a4a0c305128121b6371886c920f241c51947998ce21e6245bc8b70db125164a288e29197199433a47e18fc2232a3dfc7050f7d1e6e382879a8f7b1c143de47778ee61dda4a6c94d0f0125ce0cc818912e51d5e3ae87568eeb1dd41a1482990520d0a4e1c9c30685272e185821505f121960918864924b02bc492490b825a03e4485491781be245a492c1cf04b22492414c2151051249605b88829377) (ReplayFast.packedGroup 6 0xc2c47f88bd13561e0c4b98754935724cc4b78079007a058c06b8029135602bc07087d7148d24be3c38215068a21ac50a8771051e24bc4f749a98f0e08544d447878f0e0a1c51c47878f0e24141a2875b13c202dc4f9475b807603ec3ad87590052035c0b1893901c202c45068a47948e0d023c3c787016e27ca3c3c787050e28e23c3c78713c224cc0bf8029109208541858a0f068a1dac18280b7100e1eec45f484993c221240b18a0f06891e1e4f0817f00521e1c4f080d702fe00a407d807b118222bc48e817502ee024c3b080ab0152212c07488509097278401487ab109620144b4811d02e205bc1a08935148606dc45c82b8900b20140ca8191122a02dc50c879e900b0c2c10a88051312243a3c3c8490f0e260c0b18291051e0ac41a2892f13dd212e087884b0f0d1eae3d589af0f8e2784417834113d2078c3db482f8f8e2784417895d12760c2414589e70052260c3b4828b135e21ac3a74769868a1da401e87e9118e209406b802901fe05e44608821148d209641288ee9277035c03c893a91df00f406b8a47118202cc4774769868a24cc06b80290ed61da407f81791042251c5254769807a035c014876911ea200c07089db00ba291c026875e8f8f0a2c3e389af13a91d7e046875e8fe702d43f947e586861f941a34a0d815e2832499c93312bd283e50783468f471e8c1a3480190020d1a49ac935068d290e5218346925f0c841a347558eaa0d1a4b9c973068d1e1e3c383469307260c1a34a1994320d1a3a9c2a5068d1f1e3e383468f770a9c1a34819848a0d1a435c29b068d28ee12183468fd71fac51d848a941f283c121886a941f02d45074a47928e291a3dbc34104ce1eda4b6c96d12bd207e40f8346935f26bc40c87ba8ed701ec05b87d112dd26be05b89af068202d41a387bb0ed60a6c3a987e48ed702d43dd876b125e20541a2476b935e0d040eb82670fb51d4e4978344935f011c4d7816d0f76014405a834701ae02bc3a9876b068a057c096803d147e02dc49f82a505420a9c15b87e511e21d9c4418885108e1ecc3c8887b13f61e0c0388a21121524fe05a89af1115242e02880d702da242c0cd812d016623bc49f885102aa0084426825d11811e260cb87888ed70d1c14d876a8ea704d43a987bb01660d1c05b8a210ed60a8449549af8f7602d41a3885300a20c8c4d78321068a035c0af812d12de227c4ba87b48ed702dc05a888a920b02dc05a8a0e8fcb099c3f289048f77278405a80b70f7525d64ba876b1159284650880e3024628da4dfc2a1068d21ae122886a904305fc41048018f7e08f41318215065e20044df888e90031efc01e823d065e20043df80d70ec6085419789f513660a9c11e87bf01ae08541598961114e225c068807d130225524d9c9b305ed223e4478247112526ce0c187bf136600a44ee4925924a257a3b1c7630ec9233e30287b1119e2352453c34304c61f6a3b2c76501851f6e3ed8342915f05fc01480948ebf035c014817f104223043af88ae924b26fc492834292bf02d44af89e092db26fc1a1821512da24ce49989bf0686229c4df8343127a20a41a0821513da24cc500893d137e0d0c10a89ff137e0d0c49e81db0f1628c24ffc9ff04c200a43d049ed93da27fc50587508f431e8414b830b042a2284195878b112a0bd451181830f4a246c4b049ed937e0d0c0ed878b146124f64df834310520d0449e893313da21843a8493d926626fc1a1893d140d28064df834314020854185891905e928065008341137e20a2500c0fb127203844df834310c2096450087d5068d24ce4df834312660854185891905e924ce4df8933132e22d44148340916b0d1c4308750932f26fc1a18259039e265a499c9bf126620a41a04933868a03ec49c80e1137e0d0c499834710c21f52505c9bf068600bc0278a0a937f02e44df8323061622d4409876d12c2035401487af102226fc06a808f13320d1450980b7145d1ebe3b887af05f60bd440b81830432262c04b89b511ee09c44c389aa936b26d416f88aa942703ec0148a13127227ac4f14811816e20423f9c7f3136d27ee02389fa9497040c0b18a4b101200dc02e806f1322226a4dfc0b9068d246e0df891a8ebf20243af49b7936e26fc3f388b2925724ac074888093c302d41a387bf13c203ec45889c313f205bc3ef8a3493f3270c4fc8965107927e632e89f9106a278430c87b108ea13f43f687d31162270c0b787bf01f628d407480af0afa1ea446a87f1123e274441587ff0aae271c2a288f9132627943fe88990cf223f44f0861908ea1f4c27e87ed0fe2247c45889c302de1efc07d8a3501d202bc2be89d110561ffc2ab89c70a8a23e44c989e50686226405a834712ca1ec43ca89df0c9a210448448fd91fa1f743d683430cf2278445887bf01f6270c4be86c713f220d43d88619016a1974469894b0c0a19344848795137e24424e1c0b5068e02bc4e180af13ee02d41a3877d040e20dc3ba886a8efb143c23a84fd0efa278430c80af0afa241c43e89f9138e15143e189d10aae23e441c899313ca02d44fb87bf0f62234c3028a131212277c47e89c90f821f8c32e80b513c21ec44fc89f711621efc057857d138e1514287847509fa1df44698a1310fa155c47c883913261864302890913921984023883512b61e6433c815d0eae1fdc4bb88bb12a6)) (q (ReplayFast.packedGroup 3 0x230e461828f103e1dac4b187d1140927ce05b89f300521efc0bf80fb042a1e1c4df8925135a222c1a2885302c61dac432896f00f202bc3eb87db068220cc1118881144a274a4f9c9f313c11efe3c387bf015e08543eb8886937f02dc4df89e1110e02bc3f247878cf21e1c4d4892f14221e8c4d64a1194221d4c3d58771103d1eae32687ab0d6e24cc41c850f0a8a1e3c3d88619119e181410a87710f06200405789cf0aae28ac2be87eb0fae1f6c47c89d113260d043c4899d12121fca508c7870f7e26a4014892f02c6284449982150ed623fc50a8771051e207c3e889aa8fe71b1c3f947838f7e00a40b18a11042a) (q (ReplayFast.packedGroup 1 0x286c50e8961135e285a435c34510d6258c51d8819135e258450b496d93e625b44f0815f025a085407c830b11a626bc45e8a1f142e1dc446189bd068d) (ReplayFast.packedGroup 0 0x2bc05a8343039e27cc43589f312da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a4080000000000800020000000000000100080a00000a8200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a4080000000000800020000000000000100080a00000a8200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080000000000800020000000000000100080a00000a8200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 51, 53, 55, 77, 79, 87, 100, 157, 175, 219, 226, 229, 231, 235, 250] 0x40008a4080000000000800020000000000000100080a00000a8200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
