import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11d88a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf75e725a)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x10e615428)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcdd94242)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1035ff260)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe7dc838e)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x104a07) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc658523e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x73066)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12f8ae)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16a2944a835) (leaf 0x15787e))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141852))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd5da4246)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c457831) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12b826)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb5d64234)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x12263d272)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 6 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xfb5ef25c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb824c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc59893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c244)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x105e04406)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12a824)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x3703e0600b91682a04c038)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x11e635270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc9d8c240)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc558a7) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1005f93f0)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x1458da))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1288a0)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x116e2626c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c456831) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c8a8)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb9d6c236)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x125e44274)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2444788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc0d7a2f2)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x5)) (.fork (leaf 0x1d62b45588b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf95eb25a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2744d895) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12689c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x110619268)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122814)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe9dcc252)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x11c63126e)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 7 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d638c6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc7d8830e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xff5f725e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe35bf37c)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x11562326a)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x124898)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1822c4568a9) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622a452889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf15db256)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb7d68236)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13a8c4)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f44e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2d459835) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1358ba)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3946686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x123896)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1328b4)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeddd4254)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11a804)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x110a1f) (leaf 0x139842)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(conC h 7 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd260)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe6dc6250)) (leaf 0x1de33c658c7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11862926c)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762744d893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x20238440861)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10d613424)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf55e3258)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbcd722e2)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13b8c6)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13c848))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbfd782ee)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf85e925a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdd5b324a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1348b8)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xced96242)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x103e00260)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3545a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1298a2)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x11b62f26e)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc758723e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfedf625e)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe2dbe37a)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc598a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x114e2226a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd65a5348)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10a60d264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf05d9256)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb6d66234)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x12363f272)) (leaf 0x10f1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x11718f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62ec59893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x111195) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd2d9e33a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x106e06262)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xecdd2254)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb2d5e2ba)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11f637270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1308b0)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe65c5250)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1a233c668cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b22e44c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b448831) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10ce12422)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbbd702de)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x126e46274)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11e80c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x10c15f) (leaf 0x12e8ac)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1422744a88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b724c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x110e1a268)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd0d9a244)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x105603262)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xeadce252)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb0d5a2b2)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1388c0)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x120810)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xffdf825e)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe45c124e)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13683c)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x114a27)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b454831) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x133836)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22a452889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf25dd256)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb8d6a236)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x125643274)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11f80e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x6a054)) (.fork (leaf 0x1da2c45688d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12781e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2d452895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd4da2246)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10960b264)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee5d53a8)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4d62234)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12163b272)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629451883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe75c738c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13783e)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12d82a)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x128e4a276)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xbf57723a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf7de825a)) (leaf 0x1181d1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x134838)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xce595242)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x129822)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc6d8623e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfe5f525e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe2dbe24e)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x114621440)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd5da4346)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e22c457891) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c416)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622a453889) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12b8a6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb6565234)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x122e3e272)) (leaf 0x3c43c8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f23c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef3dc)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec598a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10f195) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd259d338)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x106605262)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xb255d2b8)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11ee36270)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc5388f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x130830)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe5dc4250)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11762726c)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba56d236)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x126645274)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc157b2f4)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x85)) (.fork (leaf 0x1762bc558a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10415f) (leaf 0x12e82c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdedb624c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc59893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x110619430)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140850))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x122894)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1318b2)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xea5cd252)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc758e3)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d638c5586b)) (.fork (leaf 0x12e25449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc8589310)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xff5f73ec)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe3dc037e)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x115623444)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd7da8248)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x151872))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722a452889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf1ddc256)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb8569236)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124e42274)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc4d82302)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6704e)) (.fork (leaf 0x1622b45288d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2744a81d) (leaf 0x144858))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe0dba372)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1622bc568ab)) (.fork (leaf 0x16a2cc52835) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd45a1246)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d5254)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb4561234)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1398c2)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121812)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45788f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1025fd3f8)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14e29451883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc638a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x118e2a26c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10de14266)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x110a1f)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf5de4258)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x128649276)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11718d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc05792f0)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf8dea25a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2844e89b) (leaf 0x143856))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12681c)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x154878))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10fe18268)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcf597242)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe95cb252)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x11be3026e)) (leaf 0x3bc3f8700df1b43384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 6 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc758730c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe35bf24e)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x114e22442)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x124818)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457831) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x10a60d418)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d22a453889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf0dda256)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11b806)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13a844)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63b47586b)) (.fork (leaf 0x12223c46889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e638c698b3)) (.fork (leaf 0x13a2544681d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe05b9370)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1da394668ad)) (.fork (leaf 0x114195) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x123816)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc56831) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x107607262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x112a23)) (.fork (leaf 0x1ca2b452825) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xed5d3254)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb355f2bc)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11fe38270)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 13 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5382f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x101dfc260)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844e821) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe65c5388)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x117e2826c)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3d479873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdb5af24a)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x152874))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x10d613266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf4de2258)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19a2344580d) (leaf 0x13b846)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11e88c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x87)) (.fork (leaf 0x1762bc5588b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfadee25c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2844e88d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdf5b736c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a432)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd159b244)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc568a9) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x105e04262)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xeb5cf252)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x11de34270)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120890)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xffdf83ee)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x128820)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1368bc)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c456891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12c828)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x125643484)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11f88e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x72064)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12f82e)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744681d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12789e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2d44a835) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd55a3246)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb5563234)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x121e3c272)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcd593242)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15629c51883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6a8d3)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e440879)) (.fork (leaf 0x1762d4598a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d8aa)) (leaf 0x1121d1))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x11d80a)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x12964b276)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ae41c89cb106d11a62a88555125d119e6c3825b1b1111962ca8593044d116e391845a88c716442c7822688c313f441f445b8e42089a22bc60d08ab06240e4445384ea2482228c9150a4a266c291444f8c8222dc3fe4417882e2472226c7290b2211ec21c44378e4e089a13ac91b04ea25ac138427584ea246a21ac58d124510ce17f891a8863135c48f442f88c22462216c1f3039d08de48a85f90a0e08da215c6350d2d10a648887a30902129211bc91507fe213c2924231846e08c4112408b8116113c48e4427923223442d5442583b206240e6442382b6245a210c923114a2714450441f9222021c0ec80a8883b12a4488441b8f761f0449744138eca104a20cc2a90556089220bc2070e86104e3b4822a882312b448843b7876e16c2207c0cd019e08a2206c8c5117a0e72205c7070e16089a203c8d11231081e48e873f040e1d0a202c2a1053a08921fbc4df12310fbe15382a504490fb613d828104510fa66d48db886ab0d545f243e786aa2f8a1f2c35517c10f8e1aa8bde87c30d545ee4295852a2bea1efc29515f10f7614a8af687b70a5457a43d9852a2bca164c2c915d90f5e1648aea87ab0b2457443d385922b9a1e8c2c915c90b3e1678ace879f0b3c56643cd859e2b2a1e4c2cf15910f1e1678ac6878b002c55f4311862229c21e0c31114dd0efe1888a6c877b0c4453542c185822942184c30914810eee1848a3e86170c2c519429b861628c214bca23052e0a6c50a43b9852e28421cfc90f0c990e4e4878412870b191448f4383917a112c2d1437f85d20b621bcc54f099e14aa1b9c06d04490d5e062891286ab2f640008bda86a716dc2dc85bb0b7a08ac1a8c6f30dee24ba196c157122d0ca603f807486371f743ef82268633245429589850a510c365248a4b011b1134046891c859f2b0c11f8ac485932b8457181018202138448c4101922e040449042bf95a22554569429995fa2bfc093c1270266245427f8916852b2bbc12a8af084f32ac45578a8712a22a22005c00b153e2ab2005c31906360c44539830f14ca0c3452a8309148e0b3c14a8299057e0b2413c800b1b6e36d44eb400b8016279213cc27913e50b2616489fc857f0afc50542998532286a14ac29514550b3e1678a38863729d4542431986220c3c1608a9915362a1c5448a75150229c45318a51149225345254297852e27fc1168a00852f0a5c501431194ce094c534430f85820c3452942c1861e0c44160829b052e28945138a1f142628545078a0302162802188c30b14690c3e1848a42861b0c3418582cf146d0c361848a44861728b40018a2e861328ec1178a3c859f0a541608a28852b0a6414a8a1885330afc14c8a08857f0b2415f89fa85930b241678db51b662752167c00b13c50b2613c89f085830a5414d8a16852b0a6414a8a0685330afc14c89f8857f0afc1608db31b62274a160c00b13c10afe13c89ee85370a5414b8a04852b0a6414a89f685330a6414d8db11b5e274214dc00b13bd0a6613c89ec852f0a544fa8297053236b46d589cc8533002c4ed429784f227a214ac295052e36bc6d689ce852f002c4ee429593d609e648689e6801724244ec40098012260c005425d80122604005425b801225fc0054259801225f40054257801225e400540078012259c0054005800a24fc0034255800a24f40034253800a24ec0034003800a24e40034001800224dc001423f800224d4001422f800224cc001422d800224c4001422b921e242c4954229921a242449442279216243c49342259212243449242239206002a110c87300150866438800a842f1f3400542138f96002a107c665000d083633180068417198400342098cbe001a103c65d000d081632d80068407195c00342018c5e000a0ffc62d000507f6315800283eb18a400141ef8c46002a0f6c4f1000d06862778006833f13b4003419d89d2001a0cdc4e5000d06662718006832f12ec001419588de001a0b9c46d000d05be235800682d7119c003416788c6001a0b0c42d0005054e215800282a3109c003414f884a001a0a6c423000d046e21080068227107c0034111883a001a087c41b000d043620b800682170f9c0014109800e0f940024107800e0f8c0024105800e0f840024103800e0f7c00240ef800e0f7400240eb800e0f6c00240e980060f5c00040e780060f5400040e580060f4c00040e380060f4400040e180060f3c00040df80060f3400040dd8792002206dc3bf0011032e1c28008818f08b400240bd8452001205dc227000902e611180048147083c00040a1841a000204fc20b0001027610380008137044c00240998222001204bc10f0009025608680048127042c002409182120012042c107000901ce082800480e3040c002406f81d60002036c0e9000101ae073800080d30394000406781c60002032c0a10009018e04e800480c3026c002405d8132001202bc0970009013604a80048093024c00240478122001201bc073000100d60368004806701ac002403180ce0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xeec2e98bc2877716545e843b987720f741858ad907a90ee614c8b04861b0c341ed83d307922b5a186c29916050a6e1de8569061a0eec14d83b90b310c1e3ed84cd0b0a130a0fec913060e246a0fac1f503f910ce33b867d08660b5a2f0c1250b35157e17685e08a570bb448e88b70bc101d6117807d00e9135e48a85530abd130648a884909ae14aa24cc23f093103b611f812b01fe03b2253c91108f213021bcc3791229104648884a7131e1042322c1c912ba07321cec39d1245151e2a389168a9b153448b4631873a248a1cbc39712450cd619a89208b6716cc48c45af8b5e24622d8c5b1123116b62d689188a97152c48b452d8a5a245215cc2b912390f0e000863084b7096c470425d84ba0f0a054c0a91221129625289108947128c4884643894e244231ac745123918ce3a0891c84230004108462f8e862472189c23f01d90aee15d891c857b0af448e425784ae0c4a27ac25509e918b61178074815b02b448840a5814a2442053c0a7122102ae0558910870f08b4017415d82ba245a19bc33712410cfe19f8920867b0cf4490433b8676248212cc259070d05660ac8916898708fc261426f84de246a315c803123d14a629489148c5314ac48a45258a4a2452313c805123d189612e890084ef09dc48d426d84da246a311c8a11245187e452892280130024482461b913a248a30cc7fb123d10e645389228807228c49143cd913e248a061c0c312250e661cc8922879708bc21c434780120f2a1a0c341068e24b21dfc91509fa213c2944045808a100c48a430b879a0efc55c827915762a7c5518a8d14ea0c2a1dfc3bf0c32186c1df8a7506162a3c53b83bd0ad20c341dd829b0b320ee45068945141d186e1df8a89151a29d41854619950e2a3453a830a8963326c2588c9c8297052c48a461785ea1e7c16d46139666155c59a444f889e247a308c77b0f0224ba2ccc59914410eb61d68d7c8c1f0eb46bd43bf877e2aa2186c30d149915a62b48a5a8c13247432087b30e7d17ce0c3815a8bcf355c6ac837d124117961bb836d1259178648e82f50bbf19043a345db98960a0c626415b845e0a840ad45bf970616fc5c245d999361dac64e45c5970617145c245d58aca060411580050451174e5df81f9177916ae2d589188ba3029448845cb88320e820afc15f122d171e0fc8615122e244c1bd805b0659170e07f89190c2a245a2e0c2dd12de0b5a287c91b04660bfc28745b58ece1d8c49745a9922202b44a180a88b4f19ec1fa86968b3f140c284822683f307e4489459b83ba07220c9c19303220892218c12503910fae088814f0d290f16161876b123909ce139891a8673145c28c8226861f0ce449042cf845a0faa164c5130a1a089a07bc0f708622452037c06f01460892160c7130e1e089a15fc8470fae147214acc4b05263132005c2bf0b360a54164830915be0b3c0058a75058229f41e282791521002e1e28279061e2a54555800b1581166e14c8b08857f2c7458d859b16160afc586459b86122b6c1eb83df079f0a645834309879e166c1df8aab06120c3c54b459b957a0efc54f8aa6877f0c245498a7506170a5c53c4309852e0b0453f4297877e166c2cf83090616166414b459f861a293a2cdc56914b916664898a1d00be287a2cacbcb000e2f322b9cc05000a301a2b8c91b1826092c60a4303922633541818cd68adf247c6a788591a990eb648f8d79075a35da1e0cd9904ba366a188cda10012368a187c2c115060c442b4830f14c10b061e0856f061a0b022b7c56914bd0c36524830d12220224525456b92362fe45fb821f124106f65c181bd170915a652b842f14b112ce5578ab1096a12cc115415b810201d20abc6790f460fcc34b4073922e055c039815a8abf0fe429645498f5e1ea44974545841a08aa2a1c8e3109a20d2222c4450b45150642488388a7f211c41c43459a560d146964537922e151c0cc853382a208aa293c91f100226c440145238e7a2472290c1831259066648b84b90332151a28fc923113a2704452451d906a268441e451b875a247a1cdc39b1245143e48d83ed0452013c13a450b8fa61f5411344ff8a4e24521d6c8bb075a248a1b0c2ff05b50d761ae8361125912ae255891089e702a405785f900862452020c40f045201040574323864a0c8c11244f186be0d8c49644ef923609cc13b8949122513b637886fb045513ae48e874313621d12274c921010a026c19d44e78e7e2472272c7fd123d138e3bf87830455138648e822b087a104c3a244d9908e19d441a44c9834e252c0d544b98a86245a02fc05f123512de25b84b9125d130622084a4897f15cc2b7892e897b245c48d848f06ea11b41368157017201cc11444378e5210da25dc91b05fe09d2258c7770ee208aa257c6750d2d09c6138891a895b2ce45a740c98192244a254c747123911363af89930eb907f631981fd045611743aa443b8876113224fc5010933132c261446f9ac209646b144578bf2115a229c22b0c761d1a014c2db12ea0b5a012c46f006200a40128452892b31bc641449399c6095c672448d9b061232062c91303e60312248c5b51231123e48d837504e1119e2338d8c891b119c6c5448b8cee1a5a243c209041a1a5223bc1cb12c6071a23ac643123d11ce48a8527033a1492238c3ab073511be48982ff123511b648b83750845)) (q (ReplayFast.packedGroup 6 0x1eaa108c21d0421046e0a7811b09451efe48b854f09ba15323dec1ed0a991eb614482288f5724542a784cf06f22624296430d8a9e08aa0bbcb3302ee2cd214bcb830b922e1213cc29704f20c323d3c04507fe02923cec23d04721d4a3ccc3c1008a0a6a3cacc29187d15b6599856d16690e0e267860307051bae695880f1a5905b6599816d16690c3e490830f12d60cf236fc3fd0dbe1baa3c9cd0b1a3d1e46440887f10691c5638a85288f070f3c1ef47819666159459a477f96b22d820d0c917123213742a581a109211dce48b891909ba16cc0d0854a8ee307cc0e5476d970617345c244e39936138c64e419b8b62066c2d54761909e20d23afc4a9032a139a3aec91f0fa21d5e3208847033d07860f081dd122a213c1bc47558492090c1124753830a061c112475183ba045c0e5474f98e631ea3a5cb330aba2cd23a3cbe708ea2fa23a2ccc505f2331a3a1c641100d1d0648f87d1108e134c22744c5898a130a2dec4031396188a2dbc5b70b791cfe31d869f041612a2045c08b0896029239ec4c3044d1cee48981f3018516f62de892e8e73324c654473782a2043c2a6407780ee18b2399c10301d6043c29b473185fe244a35cc0590d711cb617682d88e53149408986288e33167c41a43bf877e1c564ca84fe8e1f348c69b470385fe0b5a1e2c3c504511c0632d865908ce19741e7848d07bd1bfe2dd822a8dfb092412181928def0b744b882d88de72d845bb46eb87fa213c374c699135a1a6a373c5bb08ba16c2372c2ed05b9067e272819f0c4d1b8e0e3895b03991b861fe86990dbf054427f46dd923213742dc85b28db7211c36cc6410daf1a5c08d869e88a7247420b84130892114a36ac413045618ec31a46d392460624368c3ab07311b3e48e86411186139a366c3ff10ae1a5a365c4fd0a2a166c48a46c58bf21b12364c91d11861822110c219044220da363c5f50d8b13e42f7450587e60b3a280c5050a02089a190c7e112460c8449046c381e603fc18946c1923a110c46186bf923a190435646bd923e189c315863d09a608aa104c62b0412139235dc6370785023604689108d7300e408c838682d30c7c18e822482cb05940b48228829724540f180f302951ade49188b70fa20f3217cc2f90f66247235ac24f04a20892359c987122201143d2879f014a1ac6043891c8d5f1f643ed82268d5b24743cf84e68ad334bc2b446ab9a0e3482354cd071a350f8e67b8ccb07c5198e6508cb48caf31dc648465598ee322a328cc5118cd0eee1dd8c3a8c9f309461d4595984a31022b8c5950ae119365c48b9c8c972e245d143ef87de2dca324cb5d16e5174e5ae8b7887b30f645a7429985322caa2b9cb11165515ae14c8b2487c32c4459243d387a6174c62943d3877615cc61e43bb8ad60eec1e983e117dd15ae2b58c268777191c1dd86571769191e3108655173d18862ea864d171517561f7864b16e90fbe1f7864916bd0fbe1ec864716a10f661e883d916750f4614c83d1164d0ca6117801307de0ca214cc3c705322c4a017c00f001a08b402a8231005d15be0fe87c688b315740be85d4887708bc22c843a893f08fc3ed8593093d1056310841488df21b432843e991f6193a14bc2970cc50c3614b8aa3061a15bc55b43c7852e0f1c1f48aa4875b11bc1d6465f88de197a32dc65b0cbd1a9e6938d3c8d4b34a469d46a39a4e34ea349ccff1a291a3667f8d128d0f33041f34685992e32ba341cc9919591a0664b8cac8cff31bc642467d988e3172338cc4918bd19be1ee8c3086ab2ea41aa466d97560d52335cb7f172919a65c08b968ccf2d5c5b4400b80162d1a332c00b1689198e55183c6852f198c14b8a7a8cc729dc54743119b220c421efcd8f06210f5e6c88d94879f363c6ca430986122cba1dcc3091659002e184800b16610c2e1dc8b148613198c1e783df07ae0c2c1848adc8cc70ee458c466187722c5a188cd930621119e6c28466875b35d41d6465f9ae60eb2307cd710c1d19766b7860e88df352c237465b9a9211ba2cccd470b3119666a285988ad3350c2b444939a8215a21f3ccd307cd0f9666883e48607333c249830319b9124e2498cea8ba730e42b9c56b18450f765fa83dc87b72fcc1ed43d597e20f522b8cbed07a515ae1f085710ae62fac2b58bfa8ae715cc60445718ae2305a1aacbbb06a90f265dc83c8877b2edc1de459597660eea1f0c65707c216545d885d3178116562ca8bce8caf2e6c32acb870c9b2dc4325cb5b0c932d34323cb3707b32c8c1e8c299161d0f1e55a830c853315bc14c83d907a22b5455983c685330a64580456f95420fa653b8a8a8537283c14d43c1941a0a6a188c3e906220f046cf43118622369a1f4c3e90ade0f046ce456f86223692237c46f1abe15bc6aa446f88de35a22ccc5991aba15bc6a9459988de359a2b4c5691ab615bc6a8456988de35921f3c3e7060633821f3c49319dd0f961f2830319bd0f962498cec87c70f8c1818cda87c7124c67443dd87ba0f8c2b58c0287c715cc60843dd8ae2307a1edc3db07ba15ac60043dd8ae6303a1edc57118390f561ea83db0ad62ffa1edc57318190f562b88c1a87a70f4c1ea856b17f90f562b98c0a87a715c460c435586aa0f4c2e98bc887a716545eb43c987ce0f242e98bc6879316545ea43bd87ca0ef42e98bc4877b16545e943bb87c6) (q (ReplayFast.packedGroup 6 0xf344d484388d1b312c37c8c4c87cf0f9c34943d587ce1a321dec3bd07a90ee61dc8b408d970c245a1469391061a4a1eec8831a210c0e1818ca119750f6e1ed874707ba30ca306c3db185d12f61ed8c2c86070c0c44243e5997e0f921bec8d5123107ae1be891a83cf079c48a81eb0c1a244201ac03509790f0e285890681cf039c1e146c383b21d4c0e64673909a248a317c5110d95107e08a86c286532444176841e862f00341944245848a0c5a1a5c7270ce50d166958d2d068a0d2a2dec62f123915ce2f385728b0f16f449145858b0e1614498c68b0d12089a495c641108e1a5a494c91507fe213c228492791a2100a492c6f71235243e45b89228d8b120430a858d0d890c5e18b8210921b32f41f2490b80b20e1a484c1db03a624b2483c2270592137c2bc88fa920324044914905909e0ffc34b49038fa222dc21c49018e1222f447fc57d0fd123f63e3822a91f7133426148ed8b7a248a472c0550191108e0c481d903510e062be889082f30bfc1704175922e016c1c0842302f205d449646218c821b321ecc50b0a390f46310868c851b0a3446b892c858b0f441ec84ad02da2c7a026c2c50bb22472023c047009a06a2470c911010616a246fcca5018b221465c830280cb244c02d80c480c3018403281a8861b154c18648dd8b16162411348db83da08aa162cc9b058a327206bcab1155e035c489485b90b6196246cc8c10c49235e625866318990f0e285863907850a366268c4b051a246a148c28d052224b2331c29112350f8e33183e2919f1e843cd48cd90e61f3a465c2e91239232648c845d0b9a16be2d889990b5d10fe23d843f0af61c72463c11f02460892125c24b1235231648a83ff0c1a149202ec1a500ba06aa45dc91916da16fc459cb771719216648a83ff10b10f1e4888a89078d0cf6468891881770cd405d833c915f247c26884e4914f245c2a7854b89ba152a452c85f10ca16d2213c91908be1644213471d8e3a171e22f83ca8b87170c2e348a397062e142e285cf125d090609c800d048200ec27d434181a2034c1a0840e91432e4c5b68b7689f70e1c11242cf89f60fc4167489f852e1db4115434b869624b210fc21f124122764418d0e9137111c1154899869a2482242c4850906089a356c08701121ab244bc58d11232344454446d888218e4113408d80b6123a01ac91b122e01441ba8271006a11b2044c08901191f664008003045119ce3ec8672911b016c489415f922e05744a3815e911703cc0f181a48ce719cc35d47e1851e24b23eec6770fb90d5e0f581a481f3211c3f640c381e203e4189404986ae0124061479985da0a8c37b420b8d3e1b5c10546b18c82211c34f86db0417082c115418185f2076405380af0f621ac20becb33166a05f40c08228812b069404a81a88e8b0344069892c81f703c407d831280c7245426a88490a49015e03180570345087e10f891a878f09e41e380d515391c06202872c8d0f0eac15c4385923a22f41c24661923a1f8431943c187821c02310c7450d0d0f8e3cc874507c515a61e0856889270f0424943038e8a0c0a2f3c5e70cc115c63a3857087ab1d1c1ea429b8bce0a6c3108ba287b71d1c1ed466f8e8e19ba1dcc5e707710c2e2f3830a85330a6c2f382988613179c18443bb8536179c3a383ba87df179c14d83ee8bab179c14d85d487a70a6c2f3874707a6319a2b5c29b0bce15aa323c5e70536191a444c29b0bce18845ce43d98bce0a6c1ec43d18bce0a6c1e843c78bce0a6c1e342798bce0a6c13c46678016199a32dc3c10cb50eb61e083ac8cbf0f0432f45998782166232cc3c10cb11a4e3cc86928d1b1e6434643e58e8a0f921f3c74519860f9a442c79919f5220e3cc8cfc910311e423e822690f31edc312487792220b9c0544873825604bc1124871826e04e411244d7922a135c1fc855310e1095e4228257125918be31989ad0c5d14b648a852d10e3265c27f486f92220bc401d80a490db2e0c0dd8b8490d724440ec85a890d323d43224239847208f4112486792461634468861a90c711743ac486183b2191242ec11f0b35216e69c8d171a3d2166301852490a734ac4008d2c90a30a6c2f383d1095a0f643098b20909b1f444798438908b09f413f892c90870fb410d82768157021c04484e6814f2444053894b015521062ed8c3f105f3084614482b98aa315c2ed8c210c9d204e233865d091a204a38cc84f0e3120960ec864490230d3c4904665908e20f2005c5e70cca209458f88171022002a412c3b90015205e0b68b0a8f3333c41908cf28bcf2b4407b8ad28783179c48d429b85361e64488840107811d166638cc50e8a20563dc89109027365c188481186160c2236ac6d512391d460f98750901f048c3f74807824a20161b8835a900713b413a404b8c262c32012c04b004a0e1a400c80f101a08aa3ffc131026620d23fec79f0db5035655880d5155d1fee48f863d0d3e083430c47f9923e134c31b84e48e7f1cfc48e47f7922a154c1dfc4fd077d1b9e37389188fdf01543f747f191e61f4445447ef80720e1a3f6c91f04561af431e820d0d3d1fa649188d10b791f9e4c68642870b24741c2844b09cd1f864c784a88fbb213c23047d782621f3e0f984768f9b216448f47cb922a215c26a84508f8f1a6410286968f8b10041ff8387024624523e1c91509fa) (ReplayFast.packedGroup 6 0x2874256800510a1107620e84a4945b30fc50b4a2b83e228a63a981d0944f09244074a25974a0f22511cd2b0ee634b2387c2ef0e1d0f1e1e383e094430ce4285883a943f2cf44d24833906e271c4194a1d950e24445868915095a0b143a584b294371d4c4d5472792461f443934a1988b22cd250bcc55135128365c68a0c942b0f842564a13831a063c1124a11808a010c34b4a0f98f6323a506cc3f17420ef4614483d9072268c41e4a0b9a16243468f889d1a66348c2498d370cb21e0a4a9c1a712a606a2504c4ad16c51a3625686488c1f312c626868d0dea24ba246c60f0919281e6158c3e940b19243264a03818a30a46528c3f1403323c4ffcc55135231ea144cc4b05123132415c82b135126be45b89ae93fb19042c049fb836e001444f49f996662cd40be82530ab926665b18b6d11762ddc4cc49f7991e237a454c8b7115127d65d083bc92af12b45b18b7680f301e4316470f83ca255a323c6470ae10f06351889d0e1e0f024e0c1d7031227024f9c3fb0d3127c60eb87a493df190445b875e900334ac4008d2c93db153c2688528807700ec01749eb80760e1a364c79f0cee1e6a0cac2f1108e230c364855f088625cc0ca49e98a3602aa328c91f0c82211c46184e487770eec1e9865113cf176c61049e585e624b24f1c3a50c612786327865093bf15e42bd822693bb1da42de49db8afa24624ecc4410b3d275e48a83ff109e11ca4eac91509fa212449a49d38c82148a431c76910c50f2e2c583ca93a324542a983f909fd273e28d863093632c7c4d88916883b044420e49cd831616340eb81c88e6b0bf417282da8a1b143426f8734938b064c1cb43cb88be0f2a4e0c1f303a126c62b589b0937f104c22384ea934312044d049b98f721e8416d48138b32204a102c44b040926d63d886410d2d1e0e1d6860f0f0526ce0c689aa936312b402582c4905730dc48d8c2b187e20aa4d7c64109cd26b607284f68c7318e4273455d8aba159411541b7970606dc5c249ab81e60c4a368c923053e1b424c2c253045526061dd8650914326f4291478388ce12343c1465d8cba1232428c98513010f1e53a83c6858b261453a82c48e63261453a8850878322841e046518e62194214dca75130a0a6a33fc7310cfd12563988494853329d414c43bb94ea26141dd43ef94ea26141f745d594ea26142ea456b94ea15aa323ca75130a191a444ca75130a222213cca7504f112b64c284ac8ccf2614333400b930a002c5ab8b6a88cf2284233448d914212324d4c73118d5269e4c28b54934b26145a946cf8e6231b2102c7b10d9d046e08d84130456081431a442988520b5a4d0c91305fe0b5a4cfc2ff05ad1bfe2dc86fe807b00f4017499d807a014a4cdc8f9090217ba1e9c9850e6229d461b83d29027228432f881290031dcc129880093332e3c5ac8648932f21242838834932b22dc043891c931f06cc496464b8c960ef24c6c84912c9262e42387d1106926261fe822a8ccb1f44332496b8c8225aa450cd7f06fa3602398cc610e6231843868c628e6324741518c6287d72df4450408d811a246a0ddc7310051053e1f5814f136e1a720dbc1bb036e08a208ec515023a245a4c2cb4903162d2a4c1c89d1a4519363268570930329d4309891502fa035c162497f85fe0b6a16fc2ff05bd25f615682d691971c9438d870911960b7a4b7ca7512dd25e625e8c4292ef24743d8844b0a4525d62f48b9892e719d433d82268b03247c42386268aff15fc2c0822683630fb40d8884492df2a7c13c496b923a1e7c2544969845e089a4b3c089010e18ca4b2c83b137620e2236c91d0cc211b427545d783ce175c0e440ed82d203b209ac517098504b609681350831258e17d82e705b525860948121083125760eb8189086123f617288fc8a0b11fc282495b877a2e345d047a583120722365c911014e02b43d280aa877b1b2c1de45718d9615c21e4c6cb079119b6365866c86ab1b2c1aa43bb8d960eea1e9c6cb07a5014e029838691231c6c44848fb924622f438486229023244c02d873a8eff248c47b871b0c351cd63ea88fa8e5f2e4445085bf0efd06560ca87350e5e082a3b9c899102208a20d0c9190342264c3b94575966615d459a463f902218fa46dc72911b618a24abc3a904b917ee6258c4d052a1eb22f8c5f10bf624ba27bc4f712391f66002822a8c7f22643ec433f810602ba048c091067d13de44d841681cb24743b2863e81c3038407284f70996137c39e49558a2a13f40e481d71229252648d8277129209ca27acc4b09da3132267c4cf0b72153c27a495192360dec02d826c929f07e430a842491c3244406688e0929b248c392861a8e23248c3e888f30e21252e31d87790c691b2e5d781e717590c263658309128e2ca2184c3091681251e5998b351642258458f41eb83d624824a2c47d0a091cf6357873c9287146c45b82bc8d671a6c359869e928324542fa8062879711041e5493f907a267c419493d85fe1d54014493b818a24e62ec8ca4926f07640e44935922a153c2688628926706ac02e809907d9017e02f8912920f021c0d2463f8c7e198247ec2ef125923560ec81c8910b05bc47e47118e221c9a441cb83036e2e12426c3b104b91d1e344868b08c51c9e45b84388cd319a45b68b7a8c871a2c41a416f8c8605bc252469383b206240e844399246)))) (q (q (ReplayFast.packedGroup 6 0x29ca140c0cd081e06ec10d826e84f71bd4208426587fe13fa12fc98f050a06ca0ddc2930f5902e613880b904d904b620c8a8c806b247c01a8923116e188438489271231030e24a8680811b21543da4035923200d418a8920806b06ec13d8911025a023406181f90c2a04c4489805b05fe012401a40c38e0a0f2c1ba85f9097e1e843108507031217bc09885891522244c0fe85d700b607cc12f8265005e01240bc83ed01861062046c1bb06ea2a7448982ff06c2097c046412d86ea1204489805b05fe268424782db025a0aac12f826106460d6a13dca83122506be13d8281035d095e0fd8346837b1dac12b41bb8c52244c48887b1123e215c32083ff0d2a06f42fc84a705fe023428381bb09da134429781ed151e149a0ddc91102de06ec51b41bd92221ec42fc83ff094e247c42b86410e1a1c1c28082ff011a10a437886fb088e1cac54c822a83672e0c5c281bd036e06cc14587e08c53247c3148923116e18843848927123118a65418912836b17d426a8628835f06d40d749ef8892168a14ac21f09dd0a2650b89ef05120a540db864c95471c1445f876712d522be37589bf10a514a62a985288c43188447a89228d5f22f4229420b8c8222dc539820b07ea1abc4574323805e0c8a310c8f90c41063e3b3818e8c43188418a89208c432a8c3108a83122518864908911048e244c17f82db1372247c4888247105a0dd4096835b05fe016c310825f04e92a9e3d88620954b27544d64aa3848e244c17f82d6954303ec46dc21b045118ae46d862a8fb7247c42b84cb0fb6113a493c9230b1a249a54ec13106b52a6e0b88228946b03dc51a418f8ec6104c1fe818e95332a6448f4a01818a28046524a9989a218640f6852e9207240c49141b9812e068a0d8c453082606c20dac1b9036a08a254bc31513c51be604d840e883f063420f44118df224ba0a6c3f90822053429644bf82620d6a0c7c4bf09fd01d60c7807486bb0ed41d9835c952b020c0564a93848e1c0a548c8f912621e6a547c5a70a1522ce5b088b313e92a3617f82d69517247c082810909a2236c30c4a8587fe213c4b98696950704c40f9869295031f4444b473d8be214b226dcb8d0791131e26d84c70e7929fe07784d30b4529d64b78a7494fb01841144a7b849611aa4bbc9bd12ed29e662c867e94ef19342df899087df26441f785bf0c9929d62b98a1e94e7190434b46a18c821a82538c76d10da1fc2537c2e705fa0b72536c5fb04a613d2532c1f90dc513de53684f6945b246c61b85db145914fe4b9853e8ac7104c2b185b491a718542888a6480131f04469861d00110646121819094db18ec3304a6b916e247a49bc753126d03664898a9f01b129a644f83d7800606da188c3d70621299e33b88f9106d29962fb899a94c7246430a85770db9298646189dd8892277252fc75f041612a252ec769087a16f252dcca507c90a5e14b84b294b318346214a31946213d236ec91909ba16e436e4a19824a19b24c9c3a9143112464c98490946f111c51b40d996da24645ac8b1f161a2a1c4b783e11222036448b44b7956212dc5574851888e1da43a440d990a2192406c49ef986e246c61589ef187e30842ed8a1694af13342724a5591c2244a2d1c5770dfe168a1efc51b116e0e621e7c3cf07bd22ee22084e68dbb12444c986dc8ab722ec4fa45598ab2156c4974a53820226ca528c05f050609d2238c6d112f611c2527c97b07312246119817881b3193414b886d11222ac455784b301b200140db4a4d84f20f82525cc59134929266438654948f0aa41558a2e88e30a7c23844939a1a347c69c8659075a0f3c24983de948b010c17880a494330e943a249e38766278a09ac7d50b12131c26d81349383045c4e04493891a124c69a8d010d5124ee32b893a82ff2ccc0bf8b3493df165443c8c370c9d26465ac8b6d0ae106c64c88634835f06c40d7884493db022427549af820a03ac27b43cb88f20f2a4c7cb83170a06f44c7494b87da09d2448cb0d122a19342b8876d0fe32864599463f9a5618fc69646cf91a21fc22aecb330aba2cd2108c8f30e8e22420c8c2a9042103b60c8801301d919b60c488d481d324743d4894a81c303a42c780e084830044007824087b719b41ed435586aa0f6a337c66d0cdd119e1aa866e87af119c1eb43cf88ce0f3a33fc6cf0cfd269e3678c80934b1b3c63f43b98772269a184c309134d0f265d383c8911b2cfc4d2411b82362472279c1e709e51f8e4d7891c8e1f27b448a467993de24720ddc4810375175e48d81fd111a09c2073c0e301cd15e619087e286d30da4387450d8af21432102c205123914160c585d6829f19e428241118222053a1c9c05f07250e7e10f839e807b048c01e4a4381ee28f2520c51b0c12247a4cec29f05da1bda46ccca9190e324a11ec23d133901e604780788f6b1ed446c4889823204541124571911215c24cec119133928fe30a85770bdd192e5c6864a877b321c647429b85360ef251ec91f108e1904272469d8d3a26dc34a4a3b88f611fc1134a3985da101437b4a378ed218d22e9c4ad0ba526a611983608f071964249878290f3315c4d44483890624c2425c917164205b41e9460791c6212c3038878946b1f442274a33956203645574a3184aa17ea1ddc4b3077528be46381c8943b0f7469141d583aa0742428ca87161a) (ReplayFast.packedGroup 6 0x92c40a4ae1837609d256fc1170f9d29761d58a5d123d2b760678adb807e02ba52ec84714e62472517c2f1046625fa50ac11708591ed648d82ff0f690cfe066833e8edf245c58f861315ad1cbe3b58a248c6f24643978b6d16f512be4238637095d05960b284fe8e63075c517436f82fa1bda0eac1f103a90dae1b5836f12591b1e45b891e8b6f1cc4324457f92220ffc2fc8aa70b6e25ca159c57f0d8d0ac615982b10349001e13d800705210f1650a83c48ce31dbc64d441f863e107a23ec671186e310a1f0c96f07c111e62fb844b118629721e1c47d08f20f0a56cc8f915951c0e12586770e06246a467c705119d2b5e5948a1e8c67247425487b30c652b563aa89068aaf04944e689188307060c2ab891495a7247438284a8910b19dc48a884f1109051e0a3816295a32dec5c84265909e0992567ca3313f52b3628586c0959719dc40a44cf89ba133a502c7311409221648887a307fe275c3708884959322dc3ae4ac796662cd42b08567125d26162ba8984931b23d44c6461f8b1a187a562c51b132a0ae2561c91f116e1c1a369c7050da624724a8c61312291c7e10688108da71c6c38f86d28f6b246c10e89508bfb23a42fe87b4957f17e455f45b38b662452560c8f512452a0647a8a80957f141c4cd40f381ee03cc2924abd809e09ba55dc91701fe0dec196474f8bb21d3a55cc24b049e262a499c51b12652ade1f989b490ab215448a4a43835206b428d8a42956b25cc0514859923630dc2fd867c811f023c491476f8ede3272215c7b10855213642b84d510b11a3e348868f0a491dce1bd89208b670ffc29245ab86fa234431844ef87e624aa1a4c91b045206ec10d84ee86830d041a183490e8903e607c891e8b0319dc4c542f785ee2132299c7730b01052e0a58914846b0084011891b046a0fb410d8371129105ae2d9816b0b55121e0f68695090e14ca559c2ed0f4d2ab63a988d485270fd414947cb922a0ffc3e54989820603ac48a830d07fa13fa38ac91513121c52555c7090f322472554c24b0cee0d8448d49858ada26140bb4825831220920efc1df04b9023e3e8808e8e2b245427e830d0e292a8e25880030789072e0fc861503952a7622d889686cb0d9411a88048c5b021c3ac408f91720f3203dc07b011e18b254dc92303260e6a54cc1d714512a5e17e82e305b919863cf8a728413247c26a8849041118ce3198661011202922f5c5eb0bc60f32548c91103b202a2421c84304512a3e463859a949303145248ca6949f091c4c348a991a222a21cdc923149e0e6a454c7090fa222a2545c7b107fe215c3504501922a14042924987853e1bba408c9870d3d1cc64b78810858b1cc4162891494ff2474075810508261c24319495f8eda24621dcc3b916660c241858b0d1616257c59a45ef85e217ba0c7c18f1229082e105891e832b065448e42818502246a27bc91d0f6213da0a6c14d122906c60d8891c9457074c51546e18dc22452144c289123522be457891c938f271c5474a619516245252ec10914fd1b3e38d86ce928b037c4a246fb848e1bea52aca9712452916522891088e311c44914a41890229524f1c9e3124528de51b891c93bb297448e49c393ba24724d7ca611239234e2bb88d292d7041c4d748b58756290235cc96b12390f36491861f13860f322d7c5af1231124648c84910b65182e551891c8c0f092435c408d8c16023218ec8b50c0d064618e819087971c2c1e540ed801e03b21e2c3c5193524e600e801902ed150627e85408297010c0a54927808a02921b9c84f09fa11aa051c7d1102900b6051802d06e521562fc89268c4b2154458862489db13b449143e592720f9250ac255096127f62688318936322fc460892e902326c4408445181ee03cc22846258c1618924d0c1e70bf20732409cd331ad6204a426c3631099266648f87d110a10f1664e804d0789018e48a860300c5131e3918721098e116a4c8c247133d261e4c3869a931f1c6c3928913131e34fc123891a931f267c48d49458cf60ce44a2495992b20562483c2ed05bd21be48389228f57246c1bd805b0f562542112c86f044926363e8899692db24542fc84f909ad249e48a84f91269242e49188f70e36241e49389c910cd1d86283876090a3146c1d5861e902b211c28e4811963e245c48a8b0b0c262852048c09106691dd60ec83ab0312241a3acc1890756025214ac2950eb11dbe3b78775125d0a5e1f782970c9915a62ec8c7282df1aa42b4416582de0c320afc91704520594042815e8fc308a41f6821b12911eb60f1890680ef023c03b47ab92da09ba245c64106a7211c245432386461bb41a94231844a08c4439890a8ed72d8448c8b7d0e5d1cae093898c82e3155c0b8891685af092c33b8028806f00dc16b470793fa247a37dc24b13151bd648a84f90f551bc61ff88570a5d1bbe17681788d83212441a462992260bfc40846218f6221422f7c7b305da297a2b8cb6f0ae1175e4898a9f01aa15aa2dbc9110f62129a17ac91d0e261b020bec2f5102905de5998b3502fa2454309891702ee2a6a276c58d0c3512fe0c38860895b062c430448f951224444898a9f01aa264214dc96f0bce2ca450f83e1095a26645ac8b6d0535111e1b288068853006400d801d0a1d039e4b980e7044d10461fe852c806b091c01a43238b6e1bbc1a9429390ae)) (q (ReplayFast.packedGroup 6 0x22743524729992a32aa342cc930d0919ae6498caa8c931924335400b801619aa333c6670cd519a632486688e1b002c33446f18cce19a232dcd6b0cb519766b5865c8dbf35b432d465f9ada197a367cd6d0cb90b760be878905b91126224891c8d0f003c50d45f5938a248a2b1c7630ac5110e33b8442860315f418045d18c061bc22dac68712390c963f1891c80e701cc48b4025849a00920f2c36303c906360c683248a73296448d43a78ae625ba132c26512290e8e0ec8ab28567213c36f42998532287a104c19f0fd906d62da863281bf160c06f89c1122505d63ec8a1681bf24542fa884909aa141c39481b51186246429c817501be082212bc6770d9d037e4618915109217d426a85070e52037a0dac91d02eb248448c88850b060a7c176891b06f624542838941008a21240da8577133a0c04159891305fe016c377825700ca1cec121824901a602cc5768a67153617441d183a702e911263b48449135e24e4386836e910b244c54185828a73041c4f741fb876a07ec18242b38a2223e448a8849036a14f429c896510661f4c3ea868b09060aca2e8c1bf010e1742389c91916da16fc56d462b9222120428388848aeb261432642f5923e0bd448e864111861e7c423850b0e262baa2b6c56d0aea18aa558cc7b0c9a20aa26cc7d309b119fe584867e955f2ac425a8aae8b932e142e48b828043008c01085fa8fb303ac07784f48d93041c08484f48d43006400d85fa881b2474209840c8b07248c2c18b248c571f640bb45a3921a0f066b683c08887211c3cf86a0821f1e7c569410d821e043206fc0df0a16110c20687650b451036221870b0b790ede206845d076d082648f89150a0e212426a82090c550b0616086c8964f1e8c1b7437786ee31ea57ccb2915f12c9647a808e8dff040419644458dfe111411546af923a1c2435746cf908e142c41a430191721b3a12bc3b50602095a52cca5910812c8e6148a56941328242e94b0f84aa17ea576c91509aa08da446c2471119295e5768b0e8e27247c46187130582142c52b46f189aa1bc2580cb1f122e29d42b58b00934b0a7c1748890818b03146854841949621044d24b1d96b22bea3fbc3fd0fed2c6e3828452926b0ed41d9892c8823245442b8935061a10441154a959222033454a4687810e1a1a357c6af123916a648885a9015a0be40228a72963325cc4954b178a2e20d2509c915109e2742497c05f125d25ee4918a1308e11276044849d05f11bd648a85f50de916560be82da866f30ac2ca410d821a1a6a0dcc921066e25ec19d409b813606e2039c37b00e517562ea89108fc71ec43f1480b9a56202c69645fb8bf6246a433c9230e42219a58acb090c192c4e2b9876f16192c463098a4d0d1929d658f8a74930b26143464b0f934a2c2661b8c3e84e709cc4b8826e960f1b0448f4b05824a075c0e84717923a1c5c45d4b038ae22782012c13900492c06504804b12dd1ed648d8017002a1d543da4947923a0b04275488d84961d822b9c573143e22344a383e095ff07cc0e3432d865a245a57ec68d0c952ace0438ab295f7174c57889f4818b03145518ca480e7245c02d81f300e52be650f881704f10dd60f5837510751d0e42b8742925f016c25c41ef83de24ba2b1c7670ab2158a0dac1b512292bde5128ae48f97180c3e54af587c21a32579c6410f3e1a7a578cb6d0d192bbe1ff87a30d312b6e5bb84da84f309e450f888d128e293253aca45165222343b78b0d14990816102891c92ef2454585861314e9081632088c312ee0812397c6670e5d269e3248ac50cd2274c56d4299948a0a624d2cc5b134919fe62d89a68c1b316c33f447d8c1a11f2576c60d188912f625e847c87932e3c1e449f5971e27d21dcc3b916c92b8e1dc8b6680170ee4005430986122d92562c30916cd1926184800a858b0b14324496f858a2d8a2b9c96f0ae5179e4b785e684f309e42b9419585da0652421c843123514062808922829b053448846c591ee1b123d6c6770f5924e649c891c9557091c57141ed831207b21a3c233068d0c960908324928b22dc56242f78e362aaa0f4c1e905ed12ae255891081c7038c4a2472f8cd21cba56dca2506a91cbe397835494ef13f442788f30cee20d2522c2790bcd274e48c8b6d0b7e2b424e2c45b10cd241e20780ae907f24c441f445583ae11522eac1dd148915c62ea857085f3244417c80a884770bc411d82da8ae329dc2b847ad8496241c48d459d8f5a078c07a8229081e2b6a246c087111505ce04d84c882cf059c0b985b082df05bc246435781ee02242ce83569273230c4e94525808a010c29245ad9232245c2e487bf09ba017c2d6842f019122664e289228acb248c0c4839c8a4f34ac696880d11322ccc59a8939130a200448a856502da245a0f6c18b0fd224620cec19d03da149a575c19f14bd26ae205862090f31c94491437f80260034202837e8c9f0eac1d0c31507410dde43c8c370c9d0d1e1788178860b0c141bb83468fcf24e42ba89fa875b0eb41e74385923a1c241c2451f92461c8c437425d922e07cc23b41e587620794175825c864b0c944d5450191a2118c30d433d867a147a255c7e70955037e48a80e301be215c1fa850095d30bfc14f82e08b93172448c4ae7848e0d824acc91510920c62196c95906592b9661b891b08fa19f44f384bc95c7) (q (ReplayFast.packedGroup 6 0x19bc51284bd1222247c48a8aa718e612545b685c916461a141e889190fa234fc54f885707fe028c27e8b070a8223ac4718c3705121c3c68b82190ce2171463d84b30e72323c162890d11be19344c18d0b092613c40628d1f07c61e0c32a8d3313c2202c30741a7922e18a457f82c303e6191450d842f024e21cc44a887f112623ac47189a1118a086404082650dc211cc07b87f50576069c11587770b9a1d6c12d85b1042607ba1d0c91d0fb6104214bc7d1122a287c4798917122a07cc48889a1109e19dc31587ff15fd059648987d71236091c57482e305d60a7c4c88911164e0bfc48b891507fe247c48c80e106a6236c25784fd0c7a24840b282970f4a198c1a5c37104ee09c410f821d00be0d2c438814f12d10a5e14f83ab07420ed41d987e112120a5a50fc7d114ed11fe0f385f90391104648e8aa70c821ec445b871712e504de123813682cb24443d1891510ae0ffc208816508fe29623e7c85b12391b36219836f0d991e960f385f90f491d3e15482ab10e62bfa19ec18b03120cf2170c40505d20b8201bc9130c520bfc01b437f8e9e0dfa33fc2fd0cfd11ae42787cf026611aa50dc9c10f9e2454099884f08d51d3e1f08b590ae62d845bb874e9427074c5874289986e30842e48c29187e2a7c5ac8a870512284c06b82c482e303f40b84a1396b22a1c2b98b6116ee308448d89110b9e285c16286c91611236e33b884f15dd0dfe29c837e8fc3062414f83dc8f571f8448d40499236244c02d87ab0092236a3c6c911122a17e4315456d846608f409643bb92be15b2161c78d0f9d05d61dd8175078905de6108c371236326c64e804d05861ddc0bb442b8cea10aa2e7cc3713ea1e5414445c597062e142e2889f0b9e0d423a7c68d0e9d09e65ac8a9f04f22d845b68b7712322a1c2f383090ed6244c48884db0792286c16245c996b22a7c13c8b6116ee244c54385c912b627d400281b714660b120b8c17102b1283e14c8b6093df213c3c647df96b21f7a40ec1d714291f7e2e98ada8b9309e45b08a8712222ddc4ad89f50b9229c23c6c12f02561ffc20c84328e9f2a7c4898a871222192c50d829a8d8b0c24334451d80be153221dc53915ea292a1bfcc290e7230fc4868a17141e0dfa18dc51d0cf61402116c18908e107fe12386a483eb244448b86c508ee07e448d824711e60bfc27e871b11a207d40f385050392186c3a9881d03fe1f7c1168055114e089c21d880283eb234438d88f3109e13f448883ff0f46275c509816508fe11ec3c681f506351aae5ac88fb16c22db45bb8a1f12311a9617f80288cff0b8c17043bb8cfe1a1444289ef0e9e1ce217dc2fb05b505be2f38b59061223ec3b58669163e0f845b085d315b60f6c25e84950d020f443518c3712f2246c57d884102062c0c1dd873918f6195c32a890d11be0f8c4c18d0b0d561a9469b816e826f04dc09c812c95fb2db4567864c87772d64543891113c22bf4364825511060eea50fc9f5143e2b3a581cc2916052c4e5cc884116da2dda581cc37187e2c0a584cb0914612c3e0ed8844961304142594afd96b2278401086a10bf606dc57e4b0789fa18042a882649083292c42080210d4206dc4ad4acf963e2b3c48b437f8d06237c1e8837e96072d645438911142e0a2436485b70966035c5874afd81ae0f4a53ccb5911f62d8458f8917122a2c341f089c482ef05dc5188b02905f29e458a85db105d2bd65ac80210d421b240db89f915f9040e5ac8a8707c21a340818910937f26fc1154a1f96b22a1c47d8b6116da2ddc58f8917143e244256dcaf107912b3e48a8b0b0c262bd21bfcd0b06fd287e4e2856b12b6286e5578ace90b7104c27b47e39a161f8c278865b079e216c32e47ed88c61fa214bc1f10399040e14b810314350c6e18d85008ea334dc3a8476d89b621b426d83c90eda1fc434646a991be3404327cd0b0fc613c406287ec87af19341eb8a1e87bb24d4327437f8fc60f7435442d985d20dfc16c829d0e6120ee42484fd107513c668b86a686d713c41b5835a8927345c2494a7189660b1252cc0e114b110c60eb8430878b1a1463989ef110a31ec39c8a170d420f1252cc43b044d287e54f8a1b96b21934567857093df321c3428c8f0e5222124e2cb6d16ee24644ad8a7115f523ee2f38b128b0f248c2be89230e3623442c348139246234447d47518e76204a098c0451369037e06f81310ea2244a098c0df02621f3c48949658fa21b0238cc7230e4216164b98718869f1f4404785850d8104c61a7892312ca23cc09981310b02247a47fc8ff1245259648a884f025e04ac1a789231236247c26a87d1089e28e448e45999a7e2592249c6a709250eb63508a0082df16640b783ac902f205c2b946599a7e19624d7cd010f251c7664385390e7224341f38c7b0e3926161908b068e3b34046438d17191e1ca448689830d4e031438e434f81be2092062cd17124234dc69c8d2b1a5a1bac68f834f0189037e06f891e8d53196c3544817902e2b5a4a0c6cf06211c7636f89408907120c38e893092df323c3ec89fe853309e440b82988b471a0439c83d10b45259636f8d37128325041e747ed8cb61fb24a0c6590d9d227632e83ce8d530c4469b86a8910b0f4448686a31306196c69b87ed879e1aa632c865c8607329418146a58d5234d21eec3dd0d491f8e1ee8d248e77) (ReplayFast.packedGroup 6 0x16fc54385e716da19242338887111e225443f891f1a02056c423829f12261b8c21981f903e607c40fb81570dce245c58f88fb18e61b7456284f504b6274c55783fb0f02246c51286f7164e12f417582e3041e12bc24a8151064630dc2d88a9f1242345c4bc845f16020d1452582c90ab601ec2e88c2907a22c3461f86a307de285c4f08c7b02320314505425b923e1af4115863d0e3d083e48f884713e603e2104c6d70411046e0cb816f0236245a0f7c911000e247c10284711241055e3d8864112561b64328870710220fcc106815683cb2c34162419d923211742dd85ae8223044448d415b923a112c0ad418d8faa2c5a0abc6411186133426989ab0455046e0938afe8223001c08d81111232247c2be88a8828300844fc4111923e046c0a087050c82244400388c30c42246421f820502ae044414f82470c82230c3d8879712262ba415a884707321b5c190820882af244408d800702ae10fc08841578c8219dc4238157090211ec48983d90102063448b41118c82230c48887b10896211c088808109ca067c266841312e61d2449583f30815050608d8911000e081414f86f7056a0e6c490411192220fec08884aa8237046c48e8913000e050412386a512320c0448f41978f9624520a0c1411239046e08d891e831b07cc57f86e313de245208dc18d123a046c2c086fb0d4a244a08dc11b031a001c45c87d112320e0439087230592245c099859f08aa24520c6c92108e224720b7c84d1229046e48e816f0236245c48f89130a22160437d86a48237001c0b789110236001c0b7818d123d046e48f8919108e1f4409a837511722bb408d8a9d12260c1c02d81f30dfd063628c851708b61f4445c88971231046e2fb8a3f0a1a046a0b7c91d028311c449041358a3219ec41a41198cae2922062c3bd0e5101ee643868480a71ec432088470db6151440840079236244c488891f018a01ec490891902de065c00387b500a5001e61085e716b21b1418488fb0ed619bc5b68b6116ee01ec48c89170c2a144458f8c371222247c062892102de065c48e87b118e20f2c2ec8081000e244448f816f123a246403d83cb05fe24843d88641049619dc4b9823f026a267c4be8419146e01543e281e4800f2a9c36d8b0d07c21db425e89790876125408c8847123a26d41f9864110221ec436d8081122e0bfc18a824714aa05041568961146e201457583630a3622fc1ce83b5033a23044328007048e0dc417f827512920154199818d0831067648b884703de06742a541ef900608ac497820307ee039a0a0c91d0c82211c1ef8140823334fc56c8cb11a2e07bc1568c87115e34042d14053883e247442383cb010204644da81ef08020aac20c87551112014a08cc91d0796016c17f87b10c82092c33b8973025a25f409a811900a628dc20081e483df247432088470736146c0a0c19f02821c1a0f2c8030d39065e48e88f50b1a22a20b7c91b1242247c03d816f018a244c23881971382245a0cbc8f50fa22b6455586a5122505be06289211236091c18a880706be244c09281e5053e075433f83dc82c32d645438911149621043648b770966283a0adc91d0e120c9203dc0c5123e24440eb884700f6291c49084710736247428d86410f6205840cf815b01010586062807b124211c40eb8a47122224743d8891f0c820e6c28d816102b602020b0c91d123e19041cd851b1236211c48886270282092c33b899f1225056e38588ba828324743d88641108e1b6c34f8413041a226c29140818f621f4c3ea822712e613ba03dc91f108e031448887d103de045c08e8197122607bc49080c5022e246c68083ab123e1f4448b81d7023e291c0b08cb1108e2e6461086a50dee1b8c49e807b12322db46438aab05d60b8c0fc81f103ee02040ad8407112a0d143ac8953034a10bc68b819b1546232407b8141153e1fc42278b0d18e605ba0cbc91d0c821ec438488b70cf21c5c2548ac3089e2bac0cf820f12e608ac0cb83fb0d3a1cdc0fc86e283df11540624161923e031433b88f3122625744e080a3122d046e26c8880818b031448a891f1222248408d8237099611c42bf891c8237244c0f7825b1222247c48a891d154e1ec41ff848b10ae246c320869502c2244c4188911049624743d8891f0c82245442b83ff133e097415685b308e628dc08d41619a7e0a5a08dc4cb023605844b9425b9242031423841ef9242031448a891f1222096c2fc81ef0575096e12d82c31222245448f825b123a246c3d883ff091607bc12e8912858734fc14b8912857711c448e4297818a244448a891f123a246c553824b0f620ffc2458c871842179c5ac86c506122c2c2b9876b0cde2e6451284bd18e212542ec8681196230dc5b0899f0e9e245c58f861307c22db42e98afb0d1a173c38e425d826e1e9212dc921018a11c210cc91710e609720f7c911122a0ffc42b842b0f6212944ec89110f62190448a885707fe12942d9844109962a120d3c1ff1235059643683ba818b247c48a891107fe03142fc81a71226247c48a80c50f1a059448d41a7923a2a9c3d884a70fb625ca0b2c8f50fa2223435240c5923e245448883a11236246448f891302ca0a5c6588911122a0a7c2198aa70fa20eac5cc8d0110ae0ffc593899f0d9a1f1c34c824308ea321c46881a718422a1c2f38b590d8a0c2458585730ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x244c54f89a905fe1a9404f87b918e2039458f88fb12d62d841868c8702de2abc2b58b1d034e2484003805f04c609d20d3c1cf03f229940d341cf8bce0c2447d876b144a30dc29c87390e5e2b9424a8683121a0f9c2a3854d1042169469f8b6d170a1aa42db8ab1191d069e4d084d682df2e642f3808f12022d6418489230e1222dc08c88d111da062c01b8913013e23ec3b58a251222001c11986a501ca26a43dc896b061a1cbc6388a9f09fa32c42ec8d170456214c26889590aae34fc3558c3715ca14e424a86830e723404442409f89fa2124003823312220bfc35281f3103a26e44d08989154900de490891706f6001c08c8233122600dc4cf82ff00b6233404f826c8233248c479807a811f2474491807b000e0ba448988f3135101ee03d8923123e1c24393891880f7247c03d8919011e245408c8919011e245448980071236245c424892311a21f4448e823305fe232c0a0818b0b1e164457f86a512621ffa047c913000e246c49188d1123a08cc17f803d11960504170811f139901ee4898007123a321c1748c731732345c4908923150e179c48887d1011e2d640d387d706121c6c48b8b1f11f6246c3978b610ed6176c448816f144a0a84438891916da234421c8b771a02050445588b10316155c282874712aa24545858acf13aa135c424861313ea12c42308c37085208d457285390e72217c432880113f60f5c24a807b07aa12dc4158c7b191e296c4c187511a3e342c1818655153e2602047c92313b6023a0b7c21502dd067648a84fd116e112c2be860309aa081c4ea84d70889065e14c88fa82ef24341f38d010fc5013602688de82eb1d5435241518fa205420adc4df09310506491815b0c35014e10f8948800f001c0c489231232234448f818b00a61c6c07cc92311e61f4430d40539236001c0c48923123e014c0038185030e1d54352891280a7247438488b703d9001e07c800700a6160c48f40f9800e014c48f80f91216246207cc14102ea001c491891f00a623d448880f9122623d448d80a304961a920bac91b000e248c02989190b1a30842f38b590d8a0c2448b8b21102e1dac3378b611962050448f87d111ea211c09a8d3f122222a4433851f10de17d41e68c7314420ce426381eb186e244c02d81f302c205b41968101093e130c58687f307c2340469689210fbe03f425e8b6d190e2a8c536849506fd058648a84cb046d0506029800702822464485891e8283247c488800700a6244c49188f501f207fc48d40f9924624743d887090236190445b8717108e1adc48185930e9a25cc55b80e680a7247c029891501f2215c00389230282287c47986770fa2245c3ff8aff12250506490800701f2014c0b0814082b727242014141922e246c12389230e3624443d1891f122a215c1ff88f30cee1f4446d87dd06a6050427e8b0702b61f1c489886508ea0bfc0b7891903ea038421c834b115609ea0b7c29d048905863eb891281f303e448c415b8f6e18920a0c7d1122a215c1ff891d08221ec438488b70c82188426585030e86121c18c40f99226014c48f89151222001c48d80f903fe050208cc9230fa2056a07ccc87173230842f380f916b21b14233830900a62c2c2b9876b144a12f44888007123e24540b78c73092a050449187d11a7e30dc4bc891312360bfc6588b610d4a0b5c0ba891b1226244400380f9123e014c48a81410d4a092417f82d7190e2e646108a870bce2d64362846706122c2c2b9876b144a12f40b78c73092a248c69f8c3712f232c40f98aff08d62684095812704ca10144eb853d153e2db43668b2102c20a2431e807b18f612cc68083d1023105d648b8b1f0c262c1c27e8aab0a82217c1f08b1d1626150c68b88eb185201ec3388c3f0e7224341f386a9191e31ec50b86a10fb2200468083c48237247445b85de8233323c6808119023605dc46f415b81c21c640ad416f90ae0ffc49187b10e1222dc320842b0b4e1fb20a0c923123a104438488b70b1e1fa2029c053024a075c0e44053800e248c48f80530cee23cc0518917131604740eb81cf03e6244a08dc0c5191e046a088c14113c1014e48d84311a02001c07c8913186e014c69f8c2118e62e642f38b590d8a119c184881d11f61dac51284bd092a247468b89211962075c0e486e30246047c0fb81f1080a044437b415b908e248c3e880a30cea0c6a029c91f000e248c32089110e12014c33d815b1231044664382eb05c62a7c1a286ab0221056e4918709116e19043f6867500a71f4445b862115861d740294157874e2dda088c97918e630a4591811082a323cc56540f9800e03e448f89231172161c48c411b921a193a07cc0071246247c3e8891b000e248c48c857d11a2247c45c8623131e1c944098c7302a20674488819714ca1b7427a8205173230842df8a870bce2db43248467196234044898a9f0d4a1bdc125836f0dc60bac17180f903e207dc0f98921155e23ec5808c37068a345c56283eb0e26156c33e8979185220bc591811a82a3247c488891702a22bfc48941518266045c0b741199a02247c63e80c5191e243432788df0ad2046208dcc3f190e05d2088cc3f02e9001e48f8911000e081408d811111ea11c4490411b923e244c003891102362574488800702a2244c08d891e82a307bc08888f3196223ac0038911063a34fc5cc8c211232) (ReplayFast.packedGroup 6 0x246c01b805305fe08cc0478917137225f448f89110bee247422588c308f201cc4d683c30839023e029891b006e2484003837b00b61ed411e856d01fe04540f9819301da051c0e84073923a230c31c4053805e246448888d3122e270401b402f9236246448e80371242001c488891f005e014c38481cf11e622dc47180e5031226a417f823313721704177896b071a0aa4155874f0e62086448a8955061a256407b84d1135a135c0f38601134206ac0d281f903ee06bc044827509d6017c452854680a7179c5ac8309123e24742ec8c87000e246c2ed8c37123231c401b892108520bfc1198073011e32c406c808f000e246c11982ff124200bc48f803700f204844d1897d00a5036648a8b0b12ee184c5b0876b01c6247c48a884909fa24441ff870f123a1ec4017891911d223c41e5896d0bf2058406c818f09ee07bc1328973117e11a43768a8a81c72e64024899f13521cbc5128b1f0556098c134867d07c209d424a8afb00aa1a040b480e310561c7469f8371026e0d6a071cb1f122a184c5858b59150e24440718aaf153e15c2071cb5913f62bf2029c911123224741e58007123608cc17f803712420b6c131827500be0154071812d0a1608fc29f80e703d6014a06cc007123600dc15682331519023e0398007124200bc48f8919006e244447c88e711de26ec3c5818912aa01e448a8849123a1c143d0860b160e0ffc545870f06a207bc2098203089901e60c4891b04660da44f886e3007a047c0f881f7083222441cd82e5074a211447e85e512920d9c10e821b0e6201e4287834302f60962039c007123608cc17f802f006e248448b805b0f6a09d402488f900e501260c4813e805f247c48e891101b22454046804909fa00dc0c4891b1232001c17f8233137200bc38487d1116e03944b5830d12b203dc26889ad09ae079c300847f011e180448e88a90b22038445b87d1011a212427e8211107e2294275846d09120532047c99f026e0e3441d81a5114a27b2017c91d000e246c11982ff122226e402480d9122a13f401b8189123e2484094899f1352023c4be82a902060c541b8813706b6115c13384d713aa00bc4d68a2b0a360d743184103806e246c00382330252267c17f89a91962247448889210bce2d64184804901b225dc3b58b61122a184c27e8b0b0d8a247c2ec8c87186e24646388d3f09b2098c13a805f00b6015458f841907c208fc3ef83db15ca1254340814517322bec38e882b16da2a7c081414d88120b3a0a2c3cb01c6089a094c91d000e246c11982ff122226e448f80d9122a0234424804909fa00dc0c4891912421c14094831506e2190433b8b0707fe2a2c51b870f0506200c4a48055043a051428d83df0c620aac20c833310e20c4c22b80f712510516305891d0e0a1ae442d88a500120d42094c007123608cc17f891f123a244406c8915011a012427e89210c1619dc5838a8b102a136409482210faa28ec20d82c0827f246c11982ff03f6016c322874f04ea0e6c1d28a1281b3248401b891d000e246c024891f123208cc0b780d9115216442c78ab481b3001c01b8369123608cc17f89211382075c02481891232053c0038921006e246c119816f123a0bfc48889b906d200f40248189123e246406c813f109213f448e8705079618542408abf0bf216244988997159a20cc1f882cf081214ec29784d10fd626b209fc6e313e207c40fb8145027e047c20c839b11220e9417288fd0bca211412c894906560c9c10e889881b3001c4908037123608cc0b78d3f06d2179c5ac8309123a270447d876b16c22c7c01e804903121b142ec8c87186e31c468b8b0d07c209e406c891d000e248401b891b046605bc17f89110092247c48c83cb0a22053206cc3db15ca2e6437189f1092a271406c81f103ee047c34085391056106439c8c7b1122323c68082e514b60f541a283c0829f267c0d389a9011e0aa4155831f023e1cc428889e303aa170c0e886870bca07dc08088fd108a0d9c13a894900be0cbc2a6818304b1053612b81299236001c48883f3029e29442214121923608cc18a83650252048409640499222248401b891d122e270448a81f30312246c02d837b03f6247c48c800708520bfc11987b5134209c44dc827f04fa01cc02487d7038e07343a7812f025604cc0ed81d3142624d41d28a9b0b961f4445b8211130901ce119891703e6016c4cf89a9055609844398abb0461012648a8507122e07cc48d805b06f6247c48e800712221c14240814d0092095407e807302e226b40ac81bf098224ca0fac68b123a1e844988441128d07be4df891c82b7056c11341cf8e121f4445b88f5112d069e01e8419133d027e48a891d1092230c04f417f90aa26b20b7c315088d00de491803711ea05ba0bbcb33166a05fc290416f923e001c01b8913123608cc17f89191246232c4374037806e246a08cc57d0b720e0a088c11107a5027e48e844b06f2274420b4037806e2462047c23305ca0bea03dc539186d00de48f8b990bce023c4808b59061200dc58685730ed6289439780070232248c45b88d10e1223b40c58915086234fc1198cb10bb2244c3528adf18e229e423e8c87092a1a0406c8c2b14ae1ce40bb88df191e31ec5164037806e2a1c047890116b2248c45b88d10e1223b40c5807b000e04641198cb10bb22e64488861309fa)) (q (ReplayFast.packedGroup 6 0x2c7c54f811514ea18dc06a8d170b7e2db4005891d0bb231c46438511123e34040458205039e06546588a2f15ce2a2461081570cde136c25e80c307a201fc6108a4b12f230da03fc739121a260c27880e3079e1b3c07f863f019a020c5484077923a104c11585bd000a103c24e404b923601dc37b82f10096247448f884711860dbc06f8917006e112448c8a630a1a065420589bd0cf624e436c822b0b421fea03bc0371232012c48e804901be245c288808b02f9012e48d81e1133a00dc47c80df122e144448f89210096092412186fb12f5012e48d82ed02f2244a024c0df122e00dc30a8918806f07840c489190b7e2db4024891f118634042ec81b1190e2e640f0891b02fa077406f8b1f122e18bc2f0885d148e00dc02581e102fa077452381cd0092247c0d8891b05da26743cf86770c82211c508892107360adc0c88a8f00fe244a025cc710c82211c1028a890bce23ec08c89a713a628940458cb106de1bdc22482f1184212f406183d112262a7c2eb80d50e06267c02582090eaa256c68b822f00ee2c8c4e387f1009a2c340df408b923e081442386411186077406f89170e0a1e7c33b86bf1422022404585d50bde198417a84d309ba042c3de8618809305f40d8891d009224820d8c1b10e8207ea0d8c1e102fa07740d88919123e246c17b8301032a1bda0fdc9191236078448e899d0602247a0f0c91b12460bdc48c857d0fd222e448f419581be245c2868194836b0bb437b82a1127a244a0c1cc371a2e25e40c141b1872a291a0c1ca4b0293030c0a4417d922a05f406f89170a9e060c0d889231236083c37e8919109e1f0c1fa81fb099e247c404850d008a17fc30284fd03c213742dc84910c3a244c4c3891d1186190420581b4841f05f406f89170dea245427e81e1039a07e448c884f0f86153c0c183f503f613742dc849083f7247c2bd859713be142c3fc41b181be245c27e81e10e822acc48e418f83d624ba0c1c915109e0efa0bec17d123a037c48b8915109e060c0c789191236247c28684d5089219044618a3d0e2a1864206850b041a25cc1fa869b145e244a0c7c17d123a037c48b891509fa1c140d8891e82fb246448d818f123205f4490891f060208b20c7c99d0f32248c47f88b9123d05f60be80df122a245c27e892303f6247a0bec91b122a037c48b8247109e060c120817d123a063c48982ff12fa185c22988c3123d063e06f8917122a24740c788c3123d05f6490817d045a09020bec0df122e245442781831236091c0be891b0482091c1768ae9122505f610786af02fa0d8448942419236246449182f70afa1fa445c891e847b192c0904231843e00ba107c915123a22f40c7417b8e36083a088c65d02f6044210cc91d0b760edc4e142159246188c210820f8e4a1cb2103c4050ddd080e1a0830e83f723cc1a740b381a603440598745126a0c120f7c089092e023a0d8c4d5123a215c3cf8641033a06c20edc0550481074e48a8b0b162101fe03f8317016602ba0c7c84f0306063c48e41d18642150448f412198e22c8c0e380d70241071e6388b230f2a31c448e87390cd625bc27141bf87de05620cec19d122901264918189035e0a940244157953e29d458f89170bae012e0ab804b12ad0536591814c835f248c1d581890735053639c890d13061a9c07183cf0d9e03fc0888527029a1e4a0d3c7390f2a04b6500812c829f062c2f485e0829b237c346814e80f7030c37983d112b61e5403d8739029906761fe8528831f1e7c58d41838fee24520a7c64d029d008601086c902aa15d20bdcd010f2505c64ad87e702c105be1dc870c82672b8c386411982322b8a08ac11515c5045e08b813282c328240adcaf113e9055601086a1036d0236473808c825b243450e812c825324341f3812882930f440aa41438292050c0e44159866e0dda04fc5d9013d055639c86a3121a03644c180ff1139053e19b8377191d053648689830d4e038c1e786cf01fe044440083ad0f2504b61f3812c828f245418689fd045504ce09986c1122904fe285813e828b282456d413f91ba056a09bc97914961ce41ea86a301c60f3c36780ff1306243452d8cb1191e23e44ff8b99141904b6353859882430f4448681208253287435380e306221b3c4d781108243260c39d810301fe2502026cc8f0e5224344c184f101c60f3c36780ff022218fc02687928233179c40b88fa822b29d45228af8822334e432c41039a6e197a07fcd370cb1038e69f86de81b334fc32d40d7892a1a1204fc60d0d05023e493891080f307e40aa851c80e7044442540658fda248a031c2b3122900de30a8a64801323bc004402f84e6246a003c913005e00dc00389a512350026432800880930eac39882a7073500f65ac80d710da2812017c911007a24540178919123a012408c88bd0e12180c225891b000e0bfc11989b9082e0fe425184b500ca245c0ce891e8093247c01b891d12360bfc003823300c6014c48889b9005e00f448a86031242012448b84fd013d018e003891b04660bfc01e8911005e247448c80371372014c48f89150a0e247422588c308f2018c1fc841680a71c144be403d923a246448d802f00a601cc0038911006e248417f823313720e140c8891f000e08cc01e81930602267c155873080e7073c48f4053800e248401b8079123200bc488891d000e) (q (ReplayFast.packedGroup 6 0x62434981f900320bfc0f989170c5e247c0e785650b5607c442389e3005e190430b80fb03ee0ab405b807104d6024c041805d111603dc0338237037202a443b80cb13c9024e11481bb050e0a1434f892d05e62aa2038c91d001607640c4891f0c82246c11f89171232252410f8aa10666218c041805d1366108c07b8915033a16b42d384130daa039c0a98294808f09b405c8aa1081e011c064404f808a125c0564037808a125c54a402f83d60dc4533896312fe0bcc2f2401d831e09d200cc005031200ec155800f124205a407d869303ee07c414f891d003200744f1891b05fe013c13a81bb05160a3c49683a905e6077c16d8aa90f9a2bcc48f401d923219b414f891d039e247a002c9190cda0a7c48e8005039e247a002c91b04663084005869303e6245c0c489210c5e091c61b866d0076345c16a8cb105a20b2c12582ab001e05a407d8b59163e05bc1dc8b6d12320a7c48e85d9190e31c415681d901aa00bc0f5885f10ca247c320884700c617ec01b801d000a086c5118071016e0a0454f88110d3e29d454487af0f521dac37985b7114619bc1e4864b10b22c8c3ca80c30e7204b2038c91d108e018c2fd8641184230dc48d8b1f02de0ee448b85d918e2035404981bb04de2a7c53a876b0cde2164061809b008a01c434880a70ed21ac43b387630bfa13742ac8078813729d43798b1f07721dac3208c21136a1a5c54487af0b6e17141e4864b1646069a01bc1d9053e247412582cb123608cc48f8921108e018c320802f03d60b440c4803b0556003c0b480fb081e024c11480371242246c119891f108e0a7c48e86410d2607cc48b802f10ca217c0c4862f0596092c155803b001e05a433682ad03b2000c04d89b3007e2b74199818113d218c204dc641122a2a9c54880a7008a1c3c34b84130f5e1ea44b388bf08d21cf2031c33f026202a201bc91b03762af4114402f923e246c119869303e6245c0c489210c5e091c336803b05a20b2c12582ab001e05a407d891903ee07e4643829f123a0ab40ec88330c82211c2f485ed0bba20f40d0802f123a190407d821b081e024c48e864103b21ccc2098071136a03cc548831312ce0ccc4e7402f9a0200bc1b6809b006e294c031409b8826026c19886310a36264c2de849d14bd026e42389b30626245422883f503de171c285402f923629b442381f3122e18bc4198b6d123207e448e85d918e207640178733082601c44da80f301520c4c0dd8101125e09ba017c8470c82308461b8d1700162d640f98b1f02de0ee40fc81d901aa1ba4408869f008a2a24054818111f6033c05b840f0ed61bcc54f8a23005e001433785b7018e21641e4833b0186040409b8037113d024e3748811008a029a038c1ef0d2213aa01dc2ab00761d5448d403b80e2106414f891d05560aa404989150076213c48d82ff00aa185c27d804514e6247a01dc03b1235024e20c87ef123501c6125841900162d6434981f3163e05bc1dc8b6d123207dc0f8866d053e24742ec8c8718e20aac154818900e2308433b89b71552246c61b8cb112c61ecc17982c7144e015448a8b0b09f60c2c022876f0ed61bcc567866f07922b9406189211a2e0d1413a81910c9614e439c890d07ce1a8c48f8d01039e19044c181030d2a0f3c14886cf14aa03fa038c03b123501be24b869c80b3248c46884ec8053248c468861e8047008c0ec80590052191448b4059923e1f44014891700160764043875911a2062c0378059025e026c04980710ee6057204dc51b08421e64476406f8016247c3e881d9010e1d6446880f500161d4c014891712420dec07e821d010e076404d833b030e01bc0c2818b123e1d6446887010e3603e207ac1850316146c2108a388053247c0a889130046247c64387d1003e006c51182ff05da32c400581d9010e1d644418b5917321bdc0148a2f16da0a8414e82491556308433381750ea61b0c556886908ce01a404a81f103ee2c7c61b8d0105620ebc1d882af051a0ee46398c9b0cfa2b445128182804723442c68023000e002c04381d911ea266404a8185030e24f448940df848e1a94489408580d60c3a011c0230016001a011c0230fa2247a011c58d0046245c30a8511010a037c043800681bf23442c687590efd02160f381d913362442038c08500e2068a011c02306f62482011c91300b6008c468858d11ee02644cc8007010e076404a8093124203f40e081c502c5026600580068047163447a809911a2064c12580230146247a011c24b000e037c0ec80871226008c00f801b123e1f44332898d10a207ac48a80f5021a057c0d14193800e0bb448982ff05b5026648982ff048e00a2049c0930131064612f8287036504466958d2d0a4e203456b8a691165036650e86a701b204441e7417d92be15720b9c251049e0d6451441658016061424640998132068a0abcb5909b6059456d414596b229141848a750ed62c7c48b89151616184c5268144823315cc379800b16b1045632486690b7e2d6418441138ef21dec2ae40a981060334054410d823a262a04bc09702e5022e48e82ed0b6901ce4f086c900e501fe58f81d3122d012e52d8c87191d0126503815913ce27fa01bc737108e190434d810d02261532005c1e10096037c48b803714c60ab4490829f009224642bb82ab123605f44898a2702d20aa40c9821909ea) (ReplayFast.packedGroup 6 0x16f4275851b0c2e00b42d5401988ba0a7c48e8769020e03ac48b894f109e049c156883906e620dc0e8803b008a0fd400c875b10c6088c100839f0ca60fa420a87e50726151c25c85510aaa137c1138579087a277401384ea807724844f1845d053e24743b481071236213c15686e90076248417f829f123a0aac156851b07520e2452e85bd0c2e022424e875501a2034c03580690bca0c3c0d680bb0df100ee2d5875b10c61e2c1098201073e11bc3e482230add00be48e8641059a1e7c33081ef0c6900ae68b829f123a1da44af825312360bfc61b8b59163e0ee4585830b122e24543098ad70ed605bc33785d9190e31c41568863043e00ac036806b00d206e419a838f07120694264809716da022446485fb10b21bcc06184db153e25e4526807f1496192c39c879513fe323c025803719621e7c0178634806f0f9c46f891f025234044ba814c8057246c15584190eaa00ac13640278f5226c200cc91d0b56146c48f86410c6500260048921123e0bc400581d9000a01b420c8027067e00ac155802d07160c8415488c7122a21c4156829f0312246c17f89a904ea1cac1f681eb012a24641368089043e0064005818900120e2c0ec891b05e200140368419004e0cfc155802d0056248417f827507da02540448255123e10a451189a907220aa4463812710e621c414f891d082600dc01d4019889a1e1427540099242001415482ab053e0ab4004801905a60b54021842503f207c40fb891f008e146c1d483a50712231c48a8873122e2124093891d1236013c42287a1011a039413a896b061a017c0a3854713a2126c30088a509d5011e00581d90086109400c82d505a6002417880050312069404a80690832011c01380ae8087247c033801905520aac00282d505a600244638915024e002c0c481d91092246c021801905520aac0028873122e246c46389151092070c004829f123a0ab428d83a907120c1402787a112da05fa021c1a501ee01a40218419019a00ac4a5406780320aa41558005038600244398917118e0a7c48e82ad001606240ec8255012a247c28d83a90712246c182804f0f4225b44d6404f83b20894435806b04050066517891a8013001415482ab118e24540938871053e247448c891f001222dc0278a2f1235002600582a90556001443981890032246400d8083123e288c463891510e2212412a808905e2049c14f891d055a246c17f8233135200ec01b841309d600243c281eb089a087c274809104da0e2401584c901e21062027c7d111e608444b2403791f2245c14f82ad006d00ee15482ab000a21c4463891510e6245c48d8d170bb630dc005888316b22c7c1dc8b0b0616184c56b876b053e24742ec8c8718e22e643978a2516da19f437980c312b614e439c8acf0c9a012402583e70d46038c1e786cf01fe34044c14037922a21240ce86bf0fd62b2a00cc0190466246a00cc08305e20aa4155800510e6231c48a8871006e109400c82ff1235006648c8089122e1854093829f055a0064424891e806f001415482ab118e2454093887110e60a7c15681f9123200dc041808905e20064424891e806f0bfc48d401985b6245c48e891b08521eac1f681eb04ea229c02f85470aa6104c00484eb123d00263c48787106d001615581890d2619b40f98919122e00ec11f800f124205a407d800500320bc4288803700120c4c48f80f7123610a417f89a911f2011c02180890106143c3d5823503d620cc498858b0905011e48d80b7019a252a021c2f103b213cc29280ae801300641788005055600ec007892102d2246434981f703e219b414f891d055a06240ec8067020200ec490869303e6245c33680190a220bc4002818912320764214804f03b21a4c0f98919007624840c482ab001e05a407d80050032245c178829f123a0ab402185530a9e15442aa807103fa0b6c00487850f76246c48f89b1008e0fb2038c1d90cda1a4c0f9803b12420624155800f02d203ec00c891705e208fc14f891d0aa6153c209891b13520fb448f88f9148223840fa88ce8087245c336851105e203ec48d83ed123e020c066833f09e60114021852c809f013c155800f02d203ec48b81f9053e247415681fd05b600243c287bb1236247c13a805f125e01e43df81eb10be154c2a888431362011a027c04f00f212ea033c9150296010c1b4891f06ce073c4f18745125a029c05782fd0e6a1e8404484eb037a246a027c10112421a4c0f989170cda1444002891903f20a7c48e82ad0aa6153c209844d043e007648d894905fe0072023c9ad11c100de3e6814b1092247a017c641123d006600c8005055600ec007892102d2002c34981f3122e24640fb81f10cda321c14f891d055a06240ec8b5912360bfc3178617123e073c320884713c600bc023851b075202ac273875f09521d940278d0113c60a3448e8641122e18bc61b891b184208fc58f816f07722db448c81f901aa086c55081b715a219bc33e803709161a5c58c869d1962258c1e58291068a2a2468b827511f6017c3798537153e136c411881b103e16dc0cf823c809f09dc1368291016e013c34a4047801619b434981f11242001448d81f3122e062431782ab0076003c0b481d900320bfc48f8847053e247448c81cf13c600bc07d804700160aac01d800f124205a4336800512360a7c48e891903b2)))) (q (q (ReplayFast.packedGroup 6 0x141c424818903b20e6c116851b14c200ac48f8641109208bc03e8075006e297c4e38293004e28f2015c02b123500ee26c8761031a0c8436883df00762bcc33086d3090a1e7c30586b90d5a08843d385ef0f36085c53087c10be100ee48d836f133e271c117875480571d544cf40278996102a00ec003068e246a00cc01d0012002c0c48d01123e000c0ec8b5901aa138c64384130866211c32089211a2e0064638802b0736146c1d483a5021e32c4013822f00fa01d448c8b6d123630dc1a3899f06de30845398523008a125c0568a89019e02cc2f389fb10022a7c46b8309022a065c56886f30cde136c33e80c3026e2aac09089c703ca192a00ec0031236011c48d82ff00060d1c48f81890c5e10cc49080430736146c3ab8919129e0e941d480190c82211c12a8a730d3e007401d80d101a620642f2828100be016c0cc403b923e190428d803b0ead007600480030866247c320891b068e211c34f8a73031218bc490801904aa0afc0518833102a0e641cb83df03d60ea41da8919129e137401d891b05fe248400180cd081e0a041a081bb043602c405b801d037201d4349806b0ea9011e3cf836e80872b2448f403b8086022401d4043808a076405680af0102125c38588b480772284055403785ba02d400240278826247c32080090312000c2198921003200ac1cd851b021e0e941d4802712360bfc00183470642006448f8641108e10cc0c481d914de1bdc4cf836f0bde1d54121852314e61a7c3858089008a125c4e380ad122a034446385e50d2603ec017c0b70501009e001891f0012002c0c48433124200ac1cd851b003231c468b8641108e104c64384e31a0207645ac8815147a1c1c48d80f7068e0bfc61082dd0a462bac569869f0112014c658820d148609243aa822b02d203b42f388fb12be0e5c58f83090ed604cc1be88c90cde17a4013402b8c82211c45b870902a217bc4924019923e211c00581890eea28d42384009923e000c0c481d91506245c00c802b0012215c01780370c8200ec48d82ff1526185c02180030865010e5538af30cc21b64022892112362a4c48b831506e20f7c48c894f00a62b4c20986cb04aa1efc02f82808077293c48d4037923a293c48d402f848e246a015c921122a00ac123891a8057062458281f7123204940ea891f0006246c50c8a4f02f2247417381cf062a0e6452a83a906d5006600183471235002628a84f90cd900163d882f88007246448d800505520aac463887310e20a7c156800b031207640158391071e0e3400482ff122a213c0938917123a000c2a9819d07fa03dc27f805d06ae247c0a886410fa222dc30482db0a6602143aa400985520aac0028873118e245409380090016245c4a7801900560e34438884f053e2474156818903b200bc4638915024e21cc48e8aa9006e19d433d8463122e229c26e881b084e13144b94037882614ac48f402f8f2200bc3ae822a805f247408487650c761cfc4b3809500ed00b654f81448057247c14f891d0012190400c800b05520aac0028873122e253c61b8b59163e0ee44638b0b061624543098ad70ed605bc610866f10e2213c09385d9190e31c40ec89211a2e00ac680802d12360bfc61b8b59163e0ee4585830b122e24543098ad70ed605bc610866f109e03bc08482550dd61efc387814700be011454a83e1146221645048157018625e4525873907aa1a8c07183cf0d9e03fc4c1890d19620b5433b8ae10d6500b627a867d018600b40ce83fd0fe634b40178a9f028900be4bc8a4b0e720f5435180e3079e1b3c07f8983121a00bc658402d853e31c4643891d0bb230dc5ac8b1f07722c2c1858917122a184c56b876b02de308433784f50cfa030c42782ad10a6104c0168cb107a21a8c07183cf0d9e03fc4c1890d0e72292c4bc8a9f028900be33b8660805b19dc017402b9a2e0a7c48e800900320aa4155800510e6245c4a7891b186e231c48a8c2110e2049c64382ad03b200dc658800b122e2c7c01d8979123a190448a884f03b2340401584f5005a067a01dcb5916160c2c48a861315ae00ec1f08a0880772d641dc8b0b061624543098ad70ed60f8456d40378c82213c16686770d5a1e9c330402d922a213c48b87d90d9228c427a814701060334453881b0b5100ae6388a4b18e224742ec800b16b22c7c1dc8b0b0616245c48a861315ae1dac0b7866f0cfa030c39c83d5121a01344c189ff0d4e1e5407183cf0d9e03fc31f886d16da1bcc567864a804f30dc5cc8a2516da2b9403d401980160aa4155800510e6245c48d82ff186e2d6458f83b9118e2c2c18589150c262b5c3b5816f00123084337812710e20a7c48e85d9190e31c4156818903b204140758253020e257c3b48019049619ec55486750cee185c658891f0c8219e42af84eb09c2146c04489730a1604fc1f0809509be2e64504815710b217ec24c815b16da030c3ca81c713fe243468b8c8f006d006614f891d0ed2094c082891b05fe30dc0058b5905520aac0028873163e0ee44638b0b0616245c48a861315ae1dac0b78009184219bc438884f0bb2321c63882ad031207644908d17003207ac015837d11a2247c6808aa707c228240ab8ae512f2030c0178cb107a2009c04485a9019e288c35180e3079e1b3c07f8983121a1ce4525884111ae29b45cc809503860c144c94027923a) (ReplayFast.packedGroup 6 0x2ae0ec800681530bb40034039958200e2011c0070046248a045c003011502860058b590bce0c22041c76b0e5e2bda000c001123d019602f806112e50006003829d123a0aa448780a90002026c04188ed03162182000c29d123a0aa4489809b0152240c01d8001145e246a000c2a901520a7448e890f0106076404d88ed031607340fc800100ca240c01d8913014202ac3d9897f123502ae33d8847123a190448b8513121e026c476805f00c2240c02d80591632023c52f810b0ec61d9c26e85590a9902a61568878814f21c446a400b8016001a052c2f71245028e3848922806300c449140438086248a023c0471245026e4688922812f0434491409382f6248a048c1511245023e08d8922811b2634491408b8aae248a044cab9124502162c0892281072a044914081928a248a03fcab5124501ee37d892280f319e44914077932a248a03ac943124501c6070892280df21a4491406d88b6248a035c4631245019e390892280c3163c491405f8b22248a02ec7d11245016e471892280b323ac4914057991e176446f405383b201f40524027800e045c013404d990e17644fb404b812a29f2024c4651245010632b83e480131e54004403992461f4402c403390220102018c0070e12247448d871b0f3100760188033015d003e02689170c26245402487f10006248c00381d9003a23d400782ed00960a7415088c7155a00e419f89128097001c029800f05da1bdc48d400f801e001c00580031246007447588e3009a245c309891500921fc4041855d03b22ccc48e863b009604f409d805b123a18ec47588e3166a2ccc2b085670a3621ec4568057158e152405686ed00de03a202dc05d0226016a02ec7090c65012e48e80070006248c00e89cb008e062c48c88d1123e248c45b87090c4501260018923000e0074024851b123e012c48e864100ba2cd4599804d122e15840018923003a238c475856700962474308891f0c82012428d80070c2624540ec813d0e1218ca02ec04703160182025c91f00ba211c024851b009a245c30989150096047c02f405d803a013448b8613122a0494003814f123e012428d805d00a6037c48d405d923a19040304049923e000c491804d122e2cd459985610ace007402e8049123a238c47586110006248c48e8641000e013448b8613122a0764599891911a21c244768633027a2732030c0031246001c026891703b2246446881cb02ce29fa024c05d000e013448b8613122a0594025801d000e013448b8613122a053c09280031246209c47a804912321ad446882148097014c003884700be012c51c891a80bf000c491801d139623d4003804d122e2cd40238477031624640fc88d102d60854298853514f5017602980031246001c02689170c26245445b891d02ca06d448d405b8efa2b1a029c0530006248a029c8f300390136003801d009a23d425f81d912261dc443987b51241013e68b80d8809b000c49140498032001a023c8f511a9003e003801d0006248c47a80470026003c00b818510ba2ab44398048808f013400e80470006248c47a800705e2013c3ce870105b6012c23b89eb0182244a027c01d008e000c49188f5000e076446a8861039a245c309891505b2048c11c84050be6244c05f86e4809b2474026800312461c2400e88f511d6238c00381d900162cd4599804f0e1229ac0f6404f90c2245c30987810e9615842b189150276013c3098915166a2ccc28d887d10ea01740d588c908b1013e2de80890f9e1752026c00312461c2400e88f5000e07640e486c703d9012e09781230093254448b4047803a23cc0018922807723cc491401d923e000c00e89230e121c9c48c4037928602f44a24021831200dc491401d924224740108003003900861168922803b008448f8919003a146c3e88438803b246448f802110de00dc00e89170c26245459981d7000e002c48e8087034a04ec46a4037831600ec0a04021923e24741518921003a245c01b80210e3606ba01bc91d0546001c00e89170006248c39187210592262c3d689128043184c48a8007123a07a409280870016075c39682ed04a2093c3728a990ea603740108177152e244a010c91d075e06a406d82bc803b247c0018923000e00dc0b689150fa200842848503086e007448c4021806e05b448a80211092000c49187d1106a1e3c34486430a022462020c08f0d3500ee4688918806f246401b891f0006246c003803b10de218201dc00700060bdc49140378006248c48c88d1030e06140c58007122600dc00189230fa2247a01bc33d129a247456a891a80571c6c491402783b210b2010c021000e000c4918709123a1c6c39281d90e5a05cc0f98912803b248c468801c8043000c49180071232234400e87d1123d007630d8059095900265ac80088033003400a8936801327fc01080488007244c003800b03b20624001891f004e0074004891f000600641a3891a803b000c2198003123e002400e891a804f247404583ab0eea0bb4043862d08ea0af407b8061017a1674020840f122a0ca44248433120a08dc40884a10cda049c347401d868e0dbc36d401988661ff2004c009123e000c0c481d90032245c41289c103e6245434988490a0e04ac00e84330c82263401d89210006006448b8825001223e42ee801d1382245448f8433131a19040f986930256)) (q (ReplayFast.packedGroup 6 0x354015800f1232024c00480231a2e31c448f806900f6020401c806d196225d40c58065145e28941aa885d18422b944238641000617bc3d880ad15121d5464388fb00a6176406186f302862a7c4ad8b0d006e00a40398057008e010400b400980562464049808b00da01a448f400580562464002807f123d0016003802b03b22464049806f031601b4034891e800701a43208a5e8003001c0028025184230dc48d8011007a00ac0058b5903b224640498b6d123e3404021800300d2190403d808100ba211c5368b9900da28f4658805900b6062c030805f00ca03dc43080a10bde245c58f86f10dee018c317846700020ac442c853f0e6231c452f885f122a2c2c01a802d00921ea44bc88a310822b3c01383e100a200c4326800907a2278406280411276013a002c007004a246c008803d0056076448c8093001a004c00a822f00fa0bfc48f8043000601a4320807b00ba211c25f80190d8601b451c89170a2a0184032853f14be17bc49081eb000a00bc019403f922e345c58f85d9190e308461b891b00162d640078b6d123224545858035005a1bcc04189790186210401f808f121a340c1f38071012225cc0268aa7078e012a01acb0b0ae50096003891b007a2464517807b123d005e1f380908023001c0088017047601da00bc91f123201ec01e40119236004401e8035000e009448f885705fe091c056802b123201ac02f8017040e01e40468065010900d601e891f00d200ac48c809300d9009648a808b00562464049891f00d201b2008c0070022103c48d824d00aa0bfc05c83711241004600381390022003401e81d9123200d448b891b03b609340128055101e0e1c48a804501120bfc0e58097049a248442783711232003400880890056024c04c882d1052019a04cc9210dd2200c1298348806b001c01e891b049a203c48a80350fad025e48c8093033610bc4724089800e062c03580a6807b00f401580890042247a044c007003a076404b802b1232022448f4097802e072409c891b000e007448e8247040d00f648e801d007607fc48d4017800e004c00b8185014d00ae0158097123900ae48d802b0f32001a01bc00716b22a2448980d5153e16dc01b89168053001c54f80b30f2a00f2001c0030051019600180648077000c01d40978006028a021c003008500e600180388047000c01140938006026a048c00301b1023e0018148809f000c027408d8006023a044c00310dd0216001820b12450206001890280ff000c3934079800601e2038c00300e101ee001871080eb000c339406f800601ba036c00311d900ae001802a80c3000c030406b800610d202fc00300bd0176001805c80d3000c48740678006186a02dc00300b501660018058808f24746388b23007d00c604f8030807b2d640ac804713fd00de01e8107006d00f65448a9f163e123c01e87f080132d6437981710011009e04c8b59004d01466108337159e1932025cb5902c20022023c1550c8d00a600e8ac100ba243c014403f8bb2236201bcb1f122e123c0be864c806331cc64380d6803b007448f4027961624542b983e1015d007648e8003007e245c48d801d158200ec0238187030a05d4489401d800e2474043800300ba009c48a884900ce01a404688350156049c0358037000600fc48b8007123a021c03380690156009c48a808d0062007443c802110c100de15c887900420722018c099034a00c4010401d88ea24740138915000601ac02e884901ee1394001805d004e2454034893f03d6212441a85090a0600fc48b80990156019c48d8007123a021c15e803700da008448c804b0a02014400e82310d7501ae176800680d3246400386750cf6246c001809b00d602940a040678a36000c02e8027122a24641e6843900be01840338584808f2184003403f807e2474054891b008e25fc48940499616046400340479232001c01389150006092c04681d9123a002c043891b007e13f403d8249147234046588b9916b22c2c1858309046630dc121875300de1dbc0418971190e31cc3728aad00d206941578c9b01860f44610876b144a25e458f884907461c3c68b8921004629b45b68183149634ac6968739069a24340888a0301b100fe0018090804f000c0138047000e247401d872d0dca25c448d4027923e011c0248007123a021c17680750a36078c0058027007e00dc025802100fe02043a9809d0125012602e83cd0092001c0c5859b000e011c48e811d123e025c042824b0e59009e003891d123e01740238027102a1eb44894027922e001c48e808705da247c005807f03c6011c0588007123a009c1768917123e0174023808912360b7c48940b18ea602c428d8037012a241c48940b18ea6001c02e81e3079a012450a89128093017442381350bc61364024408983c6022404e8081079a17ac0c58a151225009e48f802700560082013c91f016219dc048891700ba009c489407f923e0174003891d008e01fc48b88150f5a244a03fc0070c0e246a023c007123a21e448f81e3016a062c02389190072017c030807f016e245c2168912816f047c0918404808f001c560804710ba048c20240b5923e247448c800710f2026c47680f90a3605940da891a8167244c54f80d5053502c648c890b123d02be379817080a7014c48840ad8f3e165203bc2ff123500de03b80371245) (q (ReplayFast.packedGroup 2 0x2464049851b00ea247a001c919000600ac049806500da01a448f4003923e001c0028003122a246c0058b59163e0ee4000801f003609540158919012601a403d8081144621240368cb112ea017c51786410bde2b9c0118c71007d000e003891b05fe30dc005800111062db45ac8005163e0ee4568866704aa) (ReplayFast.packedGroup 1 0x1226001c000802b00160764001891d010e002401d8005012a008448f4009800e000c00e891d05da2b9c48d40058056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000806000000000004000000004000010084000000860000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000806000000000004000000004000010084000000860000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000806000000000004000000004000010084000000860000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 54, 59, 86, 91, 100, 122, 158, 205, 206, 215, 230, 235] 0x84000806000000000004000000004000010084000000860000004000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
