import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021e43a839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1722dc1c837)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf61742d853) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c234466851)) (.fork (leaf 0x1de1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xc21642a849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1121ed)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61dc39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xa213c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde13c1780f)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc588af) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023f4768bd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619c32863) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1181e9)) (.fork (leaf 0x13623c45883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b43284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf617c2d853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea39452865)) (.fork (leaf 0x20220430841) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1b23542c855)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0x121812))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be35c678c7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x87)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1141bf)) (.fork (leaf 0xe619431823) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a2344580d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b232463889)) (.fork (leaf 0xee19c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021842f851) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433829) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21842c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e434839) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10218428821) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742d855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca33462845)) (.fork (leaf 0xd219c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4778b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x130830))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda19416825)) (.fork (leaf 0x15a29451825) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1da394668c5)) (.fork (leaf 0x1622b448831) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc59837)) (.fork (leaf 0x1b21842c855) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x85)) (.fork (leaf 0x14227c4d897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x16228448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45282d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x10615d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde19c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc56891) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf616c2581b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239434865)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x10aa13) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635469853)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x1111a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c237c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19626c45883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10e1c5)) (.fork (leaf 0xee1a433847) (leaf 0x12789e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf617c2d81b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x20238440861)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xbe15c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac668cb)) (leaf 0x1101b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe1742d84b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5602c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045f8b1)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45682d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842e851) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c434851) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x106a0b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e434859) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744a88d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c821) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61dc3a873) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x20230440841)) (.fork (leaf 0x1131a7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12222408809)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xba16c2981b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x6604c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x114a27)) (.fork (leaf 0x1a62cc49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622b454831) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642a819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac71863)) (.fork (leaf 0x104a07) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224446889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b839)) (.fork (leaf 0xf616c2981b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c45782f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda1ac1682b)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0xf21642b819) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619c32863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1171b9)) (.fork (leaf 0xfa1742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0x19623c45883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1341680d)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xde1a433827) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x114197) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xf617c2d84b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c41803) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x72064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2444788b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1a233c668cb)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642a819) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x4f01e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x118a2f)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xce18c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45b839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12681c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1021842e859) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437831) (leaf 0x131832))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2844e895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b849) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a432829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda19426845)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742d84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19623445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1942682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x15222414809)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca35462845)) (.fork (leaf 0xee1bc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf61742d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ea394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac31843) (leaf 0x12589a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xf21642a849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da39471865)) (.fork (leaf 0x1021f43685d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be344678cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7)) (.fork (leaf 0x17e2844f88f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe619431843) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232463889)) (.fork (leaf 0xde19c31827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc578a7) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1021842f85d) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e23c4580f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c437869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d63346584b)) (.fork (leaf 0xe21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xce19431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10e1ed)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x10f1c5)) (.fork (leaf 0xee1a433827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c634c61883)) (.fork (leaf 0xea1a432845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd219c32863)) (.fork (leaf 0x17e2c45788f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac678cb)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf617c2e85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf61ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023045e8b1)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16625c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1822e45a899)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea35469895)) (.fork (leaf 0x1021c428831) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1722d41c835)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a869) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7fe0ff8b2687cf13945c784e687cb2c941aa8b8d06a10d561aa8b24823304643b88b2a87c716ac59642e985d20b8c11043df965612cc25d808b09e208a21edcb1f0252157c0ce43d98252137a1ebc2310ec21d621e7c3fd07f208a20d0c1a1163d0f365708ae507950f2624585b28787126c1e0c5e90b4d0efe4e083be874f0e941d3822083ff07fc4c583bf938a08aa1dec5e9013a08da1ddcb7f10250ede2f585a6876b25a44b682248767169c1cfc3a1073e08821d8c24116de08f21d7c93b164907fe593898703fe262a1d6c391071a088216ecb2905de0b721d5c35b06c208a21d1cfd91fd10b461688e18872b0b4470b438b85a238521c0c2d11c250dce1688e1085130a246974371851234b21b6c2891a550da61448d2886930a24693428f851e34821a3c28f1a3d0d061478d1c867f0a3c68d433b851e3462148c2911a050cde1488d00866b0a4467f4333852233f2192c29119f50c8e1668ca086430b3464f431f859a327218ec2cd19350c5e14d8c7e85670acc6374315856631b215ac2b518c10b3e15a8c5e85273144167829318850c4e1678c3e86232c643bf4309962a1dca02ecb1700b90c1e2278b28855f0abc4638b2a860b2b8435b881285ff2c6c051846d01b90b7e4ba8b2908c210da16ec44908710b6e58f87cd17921f2a16cc39b04410b5e164834c85ab1f443b487a685a7038458d42d19c1a0004707419d833a2c7a018cb1b01ba00c407142b7941e284411242b196460ca4022833085472c743d38bbf0f490a5663b8c7901231ae40488b26852333dc1188cf8851f34540958d16851734145b38d068513348c11a8d24831f1ba4590400b80163374666400b85a2063c1668ca3057a325415b8c85056631d4147828b05220a54151828900163f9c7f28c048017002c609428985123082151c2a318550a5614a8c3885230a44624428b85163162147c2b118cd063e16682bd05360acc15a8cb7197232946538ca11922324c6438c8118de31841698293051e31046218c3d1862063c61742d398a2312c0658b1a85a332ec66442cf859e30b41168c2e859f0a3c61842cd992e08cc64c42bd85360adc641429b857a0b3414d8293051e314c62a8c4d1882310c61e8c31031630ba166c2b518c50af61598c70856f0adc15a82b118c90ade1598c72856b316c0018c5c856731a41178c6a85630a2c14d8c5685170a441458c4685230a541488c36852b0a8c14a8c2885470a8c1588fe51fc6300a158c00b18210a8e1448c1e85370a2c1498c4485170a441458c3485230a541488c26852b0a5414d8fe31fc2300214dc00b181d0a561448c1c85270a2c1478c3285170a441458c2485230a441498fe11fbe2ffa149c00b18190a461448c1a851f0a2c611828f05223f747ed8bfa8523002c604428f8512305a145c28b051e3f7c7ee8bfc851f002c605428b98320a2658b8c1480172c4c603400980122ef4005428780122eec005428580122ee4005428380122edc005427b80122eb4005400780122e0c0054005800a2d240034235800a2d1c0034233800a2d140034003800a2d0c003400180022d04001423180022cfc001422f80022cf4001422d80022cec001422b96322c5459a4229962e2c4c5994225962a2c64598422196262c5c597421f961a002a10ecb090015086e580800a840f2a9c00542039402002a0ffc8df000d07d6457800283e722ac00141ef914a000a0f3c8a30005074e3c68006839f1e2400341cb8f0e001a0e3c785000d070e3518002837f1a8400141bd8d32001a0ddc695000d06de3488006836b1a3400341998d16001a0cbc64d0005065632580028327192400141918c8e000a0c7c6450005062e3218002830f001c3208004830b001c31f80048303001c31e800482ff001c31d800482fb001c31c800482ef001c31b800482cf000c31a800082cb000c319800082c7000c318800082bf000c317800082bb000c316800082b7000c315800082af0024314800a827f1894004413d8c46002209dc621001104e630e8008826f186400441358c2a0022099c605001104c63018008825f1804004412d8bfe002208dc57d0011041e2bd8008820715e400441018aee002207fc575001103f6242800881f7120c00440f988fa002206dc4790011036623b800881af0b7c00240d585ba0012067c2db0009032616b8004818b0b5400240c385a6001205cc2d1000902de1668004816b0a4c00040b3851e0002058c28b001102be1448008815b0a1c00440ab850a0022054c2830011029e09f8004812b04f4002408b82720012042c1370009020e0998004810304c4002407f825e001203ec103000101ee07e800080ef03ec000407581720012039c0b7000901c605a800480df02cc002406d81620012035c0af000901a6056800480cf02ac002406581520012030c0a70009017e03e800080b701dc002405380ea0012028c073000901160388004808301bc002403f80da001201bc06b000900ce03480048063019c002402f80ca0012016c031000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a4e5658b2c8d232b1c596468f958a2cb206fc0df1635037606e8b1a8b5316a4596468d845e1a92345c855164113f64288b20866b0024313431f89ee13f459b42b5866a0c7c65d8ced199a334465f82b5194a063c653431f863e333226dced309b63b52344c853164105ae0b58b1c8d0f17d409481188d0b02fc05e82208d072c7c0a6812303391a0658d8277009a037233fcd650fb2359a1eac385079e0f5224ac4950441038e0718b1a8c7b18f4627431f863e3352229c4531f5919f62298faa852b0a5463d46318c62322a33dc14902960b622bfc249048e2c8c11482a70afe0cc2320c2ef05e60b943208a568cef028c13b82368ceb3e1c2b78f888ce708545b482188cdf044c05382168cdb3a041b18e828c5708bc1c8862a8cd336d44188db68ccf3b4c4e38ed48cc700c411446618fc20744115865f800a08a232dcdf3050237c232ccdc31b8a36d46db8da91702368232bc9d516710cb61968b228ca70b24274464f8bea026c11b464d94de187a325cb27079e1926593838508920f4a0d2c1a5163d191e1c2843c8c8b2cac5708ae5164e0aac2594437887a2e4c21b45cf964a0b9423285ce8c872a7402c8a568c832a74592463f96560aac2e884b288df270c4df8b38883325ac4b783c187822cb21a9cb2b054e13c425b432196560aac2dd84b2862f028c2fa8236859b2b1c4b58b26857b091411f429b8ace051c296428196422c6c140888b163d0a462378b2c851f10644e38b2685170d4c59242899656124429a84b2823315b42e54117845a193a073c11702322c72060cb1b05a62d5c073400b851618fc144828f0566344c1488321062e002c14d82bd059a33cc67a8cbb0182329c67186ef18f1030663f8c930c8232946708c8701822c6a320cca1191e327c65a8cc5199a336218bc317195e32ec661432199760c846628cdb001633d231fcd311a750a2e6a78d4d0c7e34f41458d3e8c7f0acc687834706e20cde6988d3885670cdc31f831f19b60acc1908cc68c7f33c418f8cd519990c7e1598cbb19850ad61498caa85670a4c18b8cb085270c7c31f864105660ad431e82928c830a5463e463f8c62323231ecb1b1896015c626463b9bfe001c70046399c72001471d45bf9646391c72482f3165111ce58d8f0f08e63c322dbcb230b7e16dc5958f7d15123dfa2dfcb1d1efa15347bf45b79efa14bc7bf445388a63ea42db8fa688a72cac2298fa90b7e3e9a229c453165918de7e482871f950c8e7e880091fa50c8618b8cb5064618c415e8c90862f0c8431b8295062d18de3188c8e8c6b38b41658e2a8c67047c0d581a483432c7c0d78047034109a66da82691b6d18c664380a5191118be6708ce30e961d1c115462d9cf63a3c7488e811d0639d45cd8e6a8c57023404346298caa1c22312c22b046608a2311c65d0f51188600082eb0c4118764a6861c8c430a7c14b461f94be2fbc52c461d92a208aa30cc9730d5a1a9227dcf5d09f63d7a30bcb1f0f8e071c0de822a8c2b2cac5188be71465184e4c28b26838f2c7c29381c70f8d181e1c1837904511816591854d056118062fa86010c07020404d82288c0304842a445ff9da63b541ff89db164d0c4658f85270f8e04ac0e383108bfb07440b445f3965a2b0c5f98ac885b30e5c16c45e1845e177c04480868bbf018403382128bb301d403782128b7f16fc2e9c5b7165516b62d68b2c8b9f2c941d5822900920f9205cc3e901720fba2e5c2c909bd17265038a09044917163d18b1c8b872c94236804f06990ea61d48b288b6f2b7c2e18b2c8aff2c8c1228247049608a41ba857f166d168e0ea81d704411656591833105622cac25d84b301aa022c114459190da09bc58e45318a6214e459b458f966e09cc122823c8b1b0c1c387458996a6085a2c2c247021e08622c1c127046d15fe591853106ee0cc22bec1d7010d016647c88fb0449015e02c8057163d15ee5958537092612ca2bcc4f109e608a22bbcb2713162f9c4c6457587560caa2b9c987164d15665168b2a8a93091c11f4081846e08f40408545849208a22a0ca6f14f22cac15583288a7f0efc1f5853b93ae2774115452f8a922c8a295c111080d149e3e28b1e8a472cac2798111096d147e59584f3022212e228ac2c91649144e16084f10a1313a45b684e280b301643408b248a0f0b0420483ea84b336d412c8db689eb1d343a78b38899b01fc11440e1964210c442c4027804e009401f84cd01ca2c6c5aa80e088a73e9c7d4845315c62c9a260c55d098113ae434885289b727444e6822a89b317441e544cd96361184594435186a22c92262cd6b1b01130e6da824d1b6d1306164835881cb039458d44ad931e2c9a255c4611651069e58f81a716da0682242c7630eb1120e7c882831f250ffe76983ff1da912061c485aa88ff2c6c5aa80e088772ca421d8b9f086d11f67528eba88f73c6c13d8f1c88ef3ecc23b447996520e6421b444f889e3ef223bc44f1f7511be2d88b7b0b4d10e621c8b2888d717042d64467963e159c0d044598fa61f5c59c44559eba13d47af44539f4e174c7d4444f9f6e0a147dc4433974e10fa218c80f101a0892216c979085906fe0df8224885b25dc11241a7834e2c7a211c8350455107621b8b28883710ec59444158f260b6a209caef15ea2ce2203c4b7171212e2129cdb504a636da200c8591641) (ReplayFast.packedGroup 6 0x1dc63ce86968edb13bc2ee84e88ed317d409384de8e333cf47a947179e7a3d3a1c0cf2f1e060e0238aced91dd91c4e2df8ec88e233abc76447079d5e3b0a380ce871d391bfe72d8e708c77396c73b46358c7618d237ccdbb1ba11bde6dd8dd68ddb36446d246eb9b2236aa1a4c3491b011ba66a18d5c864b0c946ab46e39a86355a23dc47b0dc61c64798447b88f63cfa371c6e307021c5c78246e38cb61c54777465b8c721c4c76d46398b7e1c4476245bf8b7e1c1c75845bf86e61c0474f4373867e196c744433f862a18e473943158b7e0c5419f83731c4516fe2df8e5c862b198418a86ff1bd1198631b86f91ba518de31286f71b7918962db86ed1b4d16de2db86eb1b2516de1a486e91b05163e5bd85b90b6a163a1a4c33b0dc635b219dc32506923562192c33b064a351201ac00f001a08b402782e900690e0e1c1894f12b20de431244858fb60724330448384622834406848488eb2bfc3ba42cf960a2a3a031c47500c50a4e1498cd1059e18dc674433b85260cec2db8cd288a7120c229472189061c8238ec71d0e411d667ad8f6c8eaf3d647b647559eb63daa3a9cf591ed51d4679b8f4a8e9b3cdc7a447459df20e523a1ced11dcd1d067678ee68e7f3b44772473d9d9e3b9239dcea51d791ce673e8e928e6f39fc74947359cfe3a52399c36d1ccd0b466ee82d08e63377c168472f9b66371a396cdb11b8d1cae6d98dc88e5336246ce47279b16367a005c00b1af11c960058d7685271c941498cac8e4b32a466043239f820c8a1b8cfbf06450d1e7e08fc4866f3efc7e242b385663582189c2b31abd002e159800b1ac50ad61898d4685671c9419b8371068e0ad41598d108e4b0c4c6a5472386263522191cfc30645113e7da844e88a73e9422947219f46114a33ecfa10cf91c7e7cf867c89073dec241471d9ef2120a31ecf770c791c6e7ba863c8c633dc4318447b8e323cb21cacf0b07290e2e784838a88e73c1c23d84731e2911ee23d8f228e331c5c38c8f0108e63c4238cc47b1e3d1c5e77587159dae1c4e76087119d5a1c1e74d87019d0a196e73786398b7e39621b6ce2906d90da67138368868338941a046359c420cfa2dfc3730b7e18e470f86351c5d18e631c8e3c8b7f16fc72542d19bde0b42199cded06650c766f5831c8c77379c18a43738dfe0dcc31d8de50cb637d231dc63b1c051bfe6e786f99b721bde6d186ed9b1e1bae6bf86e99ad21b8e6aa8349864a350219dcce7059d0c9631b86e306920cec6848ce506491b8e6988d328c6f333c2dbcca919790a5661e8294874730ec14a432387460c8c31b8fce86470c8c7eb43a3874616dc31b8fcc8b6f0c8c7ea448389063e3c2db8f848907120c7cc463d8c7a3e342db8f828c7b120c7cb46318c623e2c2db8f808c63120c7ca4395872a11cc78c439588f63c9a1c5c38b08e63c5a1c5c47b1e490e061c084731e250e0623d8f2086db0db41c086351c6d0e0631c8e4486db16fc729436986d20db431a8e3486db18e472143698b7e39421a0c34106d218d471943698c7239021a0c5bf1c9d0cfe19f83410c6a38c21a0c6391c7d0cfe2df8e4c85a30b4419f865b1bf90cfe31d8e0a86670e54199865b1bf50cce31d8e08863b0e2c18e865b1bf10c7631d8e06862b0e0418a865b1bed0c5631d8e0486270c4c1b682b51a1a0d02189cd311a6d0b3e1678369067e0ccc68542cf9a6234d214ac31d0c620a5418a82cf062618f232bca0d0ece1ffc14642cd8b7a17542e882cc87672cb42f383b28afb08bc04e857c8bff3b4c76a85ff0cad194e59386b313a6262a323cb29073a118421b46459652112432346278bce194a311c61f14be15bc59241058462123c08581048c372c743ea86228c332b7432245fd845e18622c4c247021e16242c245af95f22bec2c14581963a00ec2fe4515953e2a7428a84e88a9308c42424087845e0284043452b965613cc2954539823a152227bc009162112de57d83d885ab0b5458e43c387862cb2141c555050613dc1b3858087e30fbc5c783f088c7158c00484630c1e189a1f6c3f316ae0fb2143c70b179a1c420b7c44d050e14e4305861a82832cac06280d5096d044611a84f3023e06ac088814082db2c740b68b6302dd16ae59685af174e16aa23fc47f01c9101e2038b2a8dc3215459040bb846602ea36fc7c7163d1b763e68b1e8db716bc59645a78b4e2cb22d8c5b116591b663e48b1e8daf1f2c58f46d58f522c721e5c3cb164d1b4e00088b08da328bc5954285850a2c0a367c93516491b36143861a88831104594443f887e2ca221ec43d16511b2e42b8b208d93214c59046c7931a2c9a361c989164d0a5e00082968d83262c59346bf84f6280a35ec93716491ae649c8b24896712cc59546b5846204121e9c3d3164d121e13d848687a30f4459346b1846a1e42357c22f010d0ca61948b228d5708b401a41a383462c7a193c32716450b8600282e0897712ec59544b189622caa354c4b7165512d625a8b2a897312e459546a5846a05020cfc19f163d05ce0b98b1c80f3000c03c416982d22c72351c16f163905c60b88b1c851b08c43ac4007800e0a321a7c34f16490cc61988b22865f0cbc591432b86562c8a350c7a716391a7e3d08b1c8d3b0a1c585435786ae2c921a6c34d16491a6e5648b2c8d332b0c596469790b22c8234aca2b1655))) (q (ReplayFast.packedGroup 6 0x13ac590492384f62ce248ac9151641247e05183ee923b028c58d491790d2042458e491590ca1b22489c7fb15c22b322bac003081208a2157cb2305ce15d2144c2af05122c8a488cb2316560aac2ca490f8ef61574592490d9642227434b8807121708fc5aa823a83472c7c0d18b4d0349242608684b2920b0a044408904920f2c6c482c0a3046d240e0d08b1a920309dc0ce48ff810608a247ec0a301bd06fe169806501b9065e0cb81f3037d23de7358e8d1cae1bfa0e4cd651ace07240e8822891eb11b4479c0a307d123c659182ab0a6a0ca23d2cb23054a0cc21c3c387058e1e92477c0d704511a7e58e876f14de1a7a476cb2b0a6a18fa475cf4d0ea61c742278f551ece1c6c38f8477113523a6038806b041d1d963b18765165616f414448e7840207ec25948e5874e21762de885c913b0a04440823e863f2c8c1938b95065d08d611a822a80ff137c274807f063d202e5938ae111051d161568b22895b2c9c25686c2856b19d46a98b1f163a34fc0d982b51ab635ba318c89d0e890e06405889d07010e8e1d1863088f719d4405889d052a20a423d8f5288e7227423947238cea1c8a31ac8290c690c5633a8829052a0c5473b434190520d021b4c82906d11cce4148732862719d418948e38cea0ad2159c675056516fe14a88290cea16fc761433f8cea20a414a833e8c4b19d414a86248c730a5441486750c710dce14a867510520dcc74e4325852a19d419246618cea0a543304637852a19d431b8dd0869319d414a8348867719d414a833a852719d414a82928b6f19d414a85b71b551ca600587288e4f002c39347138cea20a414a87128e3b0e8c38e44538746114a390c3a30e4118f61d1863c8e370e8c38d475190161d423a6c80b0e990e2e44e838a872b227477d839491c3202c79948df90163cd246ec6e50dce089246dc5f10ab611a413e860f0669236637286e7056d235e09386b491a7088416c88d1858e0fa2467c16b008205c2466cb2b045215e415384b4919704a411f48c98986370a461ca6514d62ce230dcb1d0c3619743ea88c2918f25c44b98224918b2c7436a88c397ae1712460ce8107063a0a45ec281110207641d848bb900e1002201c40308162cda45bc2eb05e2088245acb2d100e2be434c47f3963e2c9454e817f0fe510de21b8b2891672c9c75583ff10a522c62fa8129047122be7b48f4d1ea122b67ae888d1ebd22ae14a8675067613141a4867f1aa522a61ae835f166d229e1d582bf06ad0f1e15783c7012215ca452ce6d164a3a3c74888a38cda39d4450ce551cbd227e7458e8d0cda395437f4899889e1c7c23b889a8e4b11741c283e88ab322e42ac400b8cea1c9444f8d5110fa2264005489f8626002a43ec1b31a79202e79484a51e5519d668280e71a0d0e8e33a8b251f12202c43e4295913e0a5433283a2913f2c7459183a3007a0a52414c8291645227677f84511df9226e7e3832291330ad4159489789be138c09f8808912b157429648938cfe34fa448c2c9111f157426f488d948a290c115488b85820fe41f6488795f217dc1f94883964e0abc35b8572895b2f34256487f8abe14b243eca9d163d21ce2978b2a85430a84436475d844a1ddc3ae486d858a0a5a228c86d08a22c8a436c9eb164d21ae01c86aa87cf15e41f3486189be139c1608095045121762f485b289ef2bd427b485b8fa208aa42cc4551ecd215e7a88f62838335940e08d6690ab047c27983e690a73acc7638edc852732ec14948519d16397c73a47e39aca1f8c6b3430590e20c12425cf5d148a3d7a0d9cd650366359a424ced3081e3b52423c5f505920fa45d583f48ebb0adc3ae484589c62e3427348439e823d42420c0a301b920fe6b287e11acd20f66c68d94907716f42d9453b9da614ec76a4839822a12e227bca9909ed1ae616384de8ae315c458f43af964a1ae45f483ae906f35943ed8d66906b011c0cf480989de20223adc75b051920ce146822490630b1c284475d844a1d74146482f9d963b820dacee11de905fe0bf8177036a185a415c465163520a670d82ad1c3920860808b36902b29a45398b388fdb1fb45924811851e08a2405cf870ae23e2218fc31f045120262768b368fdb1fb45f487f3964a19c454e83ae8fdb2c943388a9d0d711fae2e085a88aa3154429645d590d221722e9c5d50ba51fa62fa81290ced1f9e4ab895316711f762f585a6855b0abc1568b268faf08ec5b5823c8fa7045c11247cf822e0ada3e6c1e103ba1e0a3e5c247023a1eaa3e4c14904411f1e247848d04411f1611085a30f79129650984a516591f0e11d8507048e08a23e0ca050bce0a423dfc109024a1ad23dec10902861ad23ddca9d14ad1ee61958b87065d1ed6124809b04751816158860515122c723d9c5eb0bf61a623d8cb2716560aac25984bb0116192a3d7cb1d035e00ec0b647ab847e2d6c120449594de298a249c49309291ea659581150a8e0aac31f87a7975e12c23d2c29d052d1e8e16382968f4307940f182208f3b06ac0d783ce8f27048c35a479189461284110478f963a151c08a878d82d22dc40b5478b835606bc114478996460aac2a383288f0f2c7401d81af0d451e165968adb140a1a3a3c1c301060608823bfca0b141a08923bdca0b0eeb235436941df83be042410842af855e2c8a3b9cee11dc60ffc7638ea91d65) (q (ReplayFast.packedGroup 6 0x264a550c3cf11160fbc04c8228953f0f2c03783d295172c9c35b8a8a952f049c082431d91be0c7231ac8df0c690cce46f83328e63237c39842d191be0b4219fc8df067d0dce46f8372951f2cac2e8811509622ebc2594a8b964e2b842b94235846a08a22a6c54d1645101e59587c70af2101a543c2b9052d2a1654e8a62950302fc02686aa8c4f0b24313808309bd01a61f9806907d129fe2f385f70d3529ee16c82210f061e8a221c449070a110a316ce7b0c5929e650489b294ef2cac08984f30971226e7598ecd0e86268c3a9871d089e226c23b871f0e363d9c7aa893b13a23b843b986671d7d20f66e186590cd220f250bca090c9926b62818505045125662978a17094a12ca462cb1f0ce226b23f2cd650fca359a379ce8112b23a0a378c4c31b7d1b3637986f1118916e62dc86cc8ac31b7436b80570ac20d3253ac4cb121529c633887d50dbd24de49b8b2694db0014115488f911e1574533c08309d128ae04584ba926f24dc0ff49fb9642201c51549c1964e27044fd4a61941a152252ec2491216263c095884d0a4d24d6094893494a304ac4854a4d8496091459b4a4b848e04844854a498aba188a145cb2506ae2d3c145480190be21ec34b47ff8ffe200411247ed964a15b402a834c82ff05fc3f64a478ade143452f43d98ada0f62522c9fd0d311536297854d165629bc58e4a3d814611841f448df9bc609bc6f042b391be0acc51d8d5a85670acc6b94a3b9aca359c6a98b771aa128de74c89fd1d2d28d63bf8832946722045904a31964600f40c8832d0a9a14f452c40ab842202ac1094a2f83aa127c46b4a2d940a2caa515cb21110213f215dc2bb052d0f662f483d892ab2c9454b89550d7928a6592805508ca0d32513c1b1035a2cda4ccca0508622b324c2c6ad0d1902ee1148545011e26144c389990175286e58d84610061046608c856d05922ebc2704a139646112415582b08aa32ca41c2845d0aa1282e69f86e9163a35bc6b881b31aa21b8a4fac6c1060e2c8a2a8cb2905ca27d2299c5330aa1280e4c98a019dba3b7c3338ebf0e0d27fe54e8a628d432c743e8876b0d41015e02b8b1a9387045c4e149fd873a2ca24fdc8bf095927e602c894893ef113459b49f5889211024f9c8c70e89272608984b087a32c9c1e88b5307a5270e01e8b228e5f2b6c3a845a9965a16f42d4472b8e5e1cac6da8db71b5a2e046d0490f8ba62b6c1c948e18022005c16c82c308ba0fa23a8cb2d0d1e2f84349474d831e1b22331cb1b05b2118405c866280832cac354817102d601042bc46318c621d421cac3950ea10d061ca874c863b0c741a04313862635ca46fc2b31ae91d4646f875088e7237c7a3436d88e63b64779436986d220a41b68e6890ef0da4732457186d2398a239c47311c10e2e77b838a8adf15bc5928aa10ae109be13788771639079e0f3890e92eb17244e447c1802a270a3a2c16512e91b4e0b38a0f00b21d1436942f7894a1f02150c2f7071a0a824f7c39916510a2645c82888bf32be42fc88ca917722ec59049d3953a2c94164856f09bd1ff6594845d05ca10fa3eec5350a5e187a3dfc7fb165a1ff43ee477b92ee1dea1c3c1430f7d0be617c89d285c7128417142ed85da12741c349ed929e181c4ac8234928b3d747af84fb128913de4fb84f68c4312341cb82c70c4127ae3fb876105191ee63dc8b228dd31c8c37449e79636025c07149e595f21a424f1c103166d27863fd868e93b30a5c110420f841e045458e45d59102201c2ea49d3893a21b24bdc97b1e89274677a838a939b016459249c9844a1df43f889b293871e4443649b9940a2b6c34947f592d61fd234fcb1d0caa1a7a4d9c767051926c64548330935b1f5436c40e5809e03923fac2b70fe924be3bb875a8feb2b843fa892e892f125c24c82209353194408b49a59636038c5a680e4934718c43a649a19cae397a4cec33b069213140d98d5092f33ce475a8ecd1dc23bd44bc499980c2019c10a49959dba264e4708ef108e5263e590802100321a2c364828117be025c04049798716237c7a288af11c211cc4bc8ef0931b25fc27e498b804200642a280970fad262651d8f5e87c30f8475f498780de01d410a498580d601c410a49838e1a2efc387485b8faa216a4bfc80510060892076cce319c203b458d48af9e723d047ab87590e3a113c44d84770e3e22bc38d46db80d61b6a34ecae90d391646590859112fb1a2c5ef86c892f7237c76581b5836a0e2a4bccedd0e220e2475449758b9225be45c86d286fb3a0c740837d16450c3e740830f1645259e7408b9b1d051c5638a838092cb2c84440869692c72c8434586c905022f7c11e46db80e2084a2d4cb2d0b522e9436d4961964221e443186ca92bf2c740b98b4b02e125762248b2692b72c8427e8bd30d2d255e279812110890bce1798b22819f033c114406d842201b410b48a59b5236fa316c62d114918ce3198b1e92a301cc1f84545848e15124a6c38f0b8216ca4a5c4df0186139a1c9cb2d0bd207642d542e387260a74171886c929319e44a3c655022d25162808b36928717d42c1494196460cb45c2832a927f027c357493d9ece3bd47aa838b1277237c7a24939911a049c42249378d6608aa49ac55f09bd1a5607386949263201c497caf9159924a635688b904490ab61568b22899b05c446784cc924b) (ReplayFast.packedGroup 6 0x12f410b821102de1e1c099857f01220f142288563139a1792004cb290d1217b408a85170a1a146c28e81db03220244055845f0156171c2e885cd0ba6142c58f81910122076c5ab883b113a203c406805916460454286851d0ade28145318693144a17ec256821b0e1208645bf8245050e23fc004820316cd23fe59b827b16ce2224370445f8d5217d42e385cd16461c2410c857f08be088c01d832d00b605d2472c55d16491f2e2e985bd0d1d088e1248b230a8a033c06a80c3065a0fac1f9803904461ad416c478786620ac406a85448aff091459189d7056215fa384c1f712c62472055c1910122076c08a85170a1a146c25e8213015604cc1248b688a17146c28b850d0a3a146443f419183b62d5c403883b113a203c40680590a36045428b850d0a3a146457e87090a36143457e81db16ae201c41d889d101e203402c81150a2e147428c856f140a2b6c24a86930bf6064457e8b230aca2c643c38b7b16fa12f406a85450fae085c2ef826d0452142c4724191963e06442e88a13097a03542a28213160a023c47f419196ae28142b7880f101a016458f8a63144a2b6c0c884ad13be086c5b388890d151c2635484b30282174c38485d310762c8c59e856516321a4c5be85fb04d606b413881750f9600ec3014709963e156c54b826b0e120adc33c894917051c261358b230ade1a4c53185fb16fe1c2422882b1170215e254bc1db0a36143428e8519152e2df25c1c9c302d52e0626587b496ff2c043cf816a96cf2d9c4614b7d8b9a171c4724b7b84d606b40b848e596462cdc4eb8457065200e416c8440913b146428d85170a1a2c9428e88948c2f2c8c2e685c7113a171c2e6835d0c2e22a244ec331088e275c30bca4d04d619ca0c8cadb0e1217942b981ef032210c22f6cb290bda1acc0488b570d12076c08a85170a1a146c2b788e516d6157c58f818b0d5204b426384cb113a185a5bbc949056d2276124824516d1185e44e868a83172c7c406880f164a01645028adb0d26298c57a8aef14d628943bd843103162c5433c894f0fce21ec30b4b6b83b616f45ac8213015604cc1248b699646156c2bc89d70561239628b850d0a36147428c88948bdb2d5c08a85170a1a146c28e856f15fa2da428d850d16462d5c08a85170a3a14645a28b5916d617b422883290072076451788e48bdb2b6c5028b230a1a146c2b7870916020ca4224844d088e15cc5128b61159a2be42f6855b1012132c12281d912162c6a5b5c55d16492da62ae855f0ab62c9458f868903b62034403880f00b22da422889df13d20ac45b58a0515b6298c3498a6516ce104a5b5c1410d52151426384cb12162c6a5b4cb230e122c041948449089a111c2b781db101a201c40780590bca1aa441084c7099609ac15e80a902e92d9e43d868a8bcb281456d8a63144a15ca2edc5bd03b6151410b826b04da176c54b83a68bb716cc22085e50bb6036c59b4b61901a203c02c8a6296bf01640c54b5d8202145c28686a9022a2caa57ec33108a22c8c57e832c96b304542de84bc96af145c28c8b2d16520e642f3829096a709cc59b404380861aaa5a8c43916ba11025a7c4510e1126c64eb89b0969b076c34449558ce2255201ac2210d0a00e401a410b82161ad25a4c039017e00d2365c18f0d952a0601c8a8116352d1e01c8a80968b04542de84b2968709cc07489e696831a1420e47d388c211e20c5c22511ba19e40c587d290431aa4410812d896604b43544b3f962e28dc56c833f0e022cc41b94899965e1c8444c4b3d894a21fa446c9ad04662232501cb2f1e721c4477189d11276280c4574b3b824e241234ac0e70da22fdc34a49358bea24d212fc25f166d17762ee85ef144d1bde37b831c966b04ac2934b33965a2b744f040cf81ae029c114405380e6014c06743279646151c1934b319cd6259c7364b2f9f5e17dc7d84727962e361c39346599b5e1962415cb1b0af206fc22d84691011099e594818f105610ea131c26704c608a20c5c19103162c8c4e1854706592c660858792962f35ec0ed8d7c919336846d688c88b5b2cb41cc85eb0b592c560ae8b250cf22b9a582cb21160a2c6a2d6cb2d0b5a169a589c4bb16d21aa2588c5450ce52c3e0288228958b2b64562483b8bd620ea586c68516352c2e01d836112812c262308b1a960f24ec7aa4b05920a1a2a3e4c14b0f912bee2c48afa96071be431a4aff96560aac57f4b018cca00f458e4aff8b7612ea57ec03d0e112bee2a28229011e0862579c2ab09612bae56c867f163a0724076899c914b36342618d9511492ba6594843f173210f2573c9cd075d0ea61d4841c95cb17ac33b495d93fa25ac4ae843e95c715141204adf958a2b66652818f194d2b566cb8da90de12b4e2b88e7890732cac29b88389593088405083e8907712443088399107516b65d885ac958f1fdc3fc822484bb0eac12e88a8958b0a4c6664929964e12b449485769587052c0a483a693ef00fc029832c930700dc017832c8e1f2cac153835316d212ea386c70f0e1a260c01e826f02d5275e22389f6846b10244eb823495772cac11482a907bd23ce2fa88f295730b242fa88f4956f0ff404c83f0956b2c84433868895632c843fd8688955f3a043038e82955b028c5524aab863a36fc6ea4aa99d0227b47414aa780a200cc06f4aa587d22e741f54aa39166)))) (q (q (ReplayFast.packedGroup 6 0x236406a8b230a1a145c5ab81150156146c004818f0a322c6c16f8b2911b21b94373851d03b620344038431015209ac13680b101221bd401e80b10d6602445ab850d0a2e045405580a90012076c28d818f0a322c6c16f8b2911b22f4c2b780610a2e143428d8b5902022daa030c6930bf615742af8b1f031602b201ec461014620ec20d843b0d26111c2fd803d12520364299856300c2030a06ccb2500b227cc16583eb081a153c2ad89d681ab1a3c067c7d31651030e52682128163143428b8b57022a02ac054826d100e0024373843103b62c8c28d818f0a322c6c16f8b2911b202c45ab850d0a2e045405580a900121b9c218880d03b6146c0c7851916360b7c46c8bd30dca030c591850d0a2e2d5c08a80ab019e002437384310a36063c28c8b1b05be2ca428e85bd16b20e3c14481010ae6114419882b10652035401c85da819f2d5c40380090dce10c40ed851b031e146458d82df1652236408a85170a1a10e420e82dd08a20364226813d0ae622e45a286a916ba20843498a4d04e617ec265823e81871a4c2fd855d0abe2c9458f805911aa1d1405640b188c220ec20d843b0d26114422385fb0ae622e401e40ad8d5212cc26581f7121902ae2e98adb096502a659180091652063c28d851916362d5c08a86e70dca236416f81db101a201c21880a916ae002440681db0a36063c28c8b1b05be2ca437281150a2e14342de8b59020202aa054c0a90a2e143428d855d0a9e156c59280ab00b223542e985cd0b8e1d14349857f0d5217ec53a40a988c2106c223844d08a210ec05185170a1a14742b786930bf600f445c89290ae6024410882190b0a09240308b2500b2125446785070451018629985630c2d00f658d80a308c2145c286851b0a3a1aa45ae803d027e08f40188222807b2934410827304790026004886716ae1fec3444009807a010408a80090a1a1474083817110d21a22020c26f0d910026591803d16520454286851d001224940b5803901610026591803d16ae00244b589fd022a143428d851d0a3202b42e685c70d9221a40b88041163e0184440895a80c317d4286851b0a32156c5918b2900c215fc054823d123902b65918b290a2e143428d851d0a3212f40b7866f042e01b4099868910d205c446780ad019e08a403080c3027a04ec1f940b18a2e075c0ea8a7a80bb015c02e405f8c8e2c6a020c56516f6018201ecb57001225c44b985170a36147428c880d007a040c2998553164a2d7c58f403d96ae201c0048971086220340ed896b12e62ca44fe81150a2e143428d851d0a322c8c01e826f10d221340b58171119e1c4c2e685c70082145c286851b0a3215bc02c8195164a0a6c2b186df039a0182020c9c300ae01045918b290a2e143428d85190ade0a6c2b1845d032201845ad80a90162037a020cb250cf22c6c58f8b510aca2dec4eb403d96462d5c403800912e210c440681db12e62ca44fe81150a36146432785cd0b8e00f42e3851b16522c8c28685190caa0a1c0208b2500b2045c4a48b1b00ae2c7c23080a304ee2d442b2805f01bd00f601e826b00c204ec384403d8b8e17345918b290a1a146c28e851902d605c401e8041164a01644e1867916362c7c13b856502f215fc3d5464f8a2e143428d84bd0e5209ac370828109de132c3278b688e53143428b84bd0a362c8c0b782170266156c2bf4713964612f40b78217026615fc09e813b04451c0658b8aea8ceb2cbc44d465b962e2b644ce4381965e25e214aca3715b22c5c46f838110520a5433a865b1dd9198659788ae8c732cbc4754637962e2b64455447b946e2c5c56c88df08f5189651b8700862b2c5c56c88df062917b651b873a88fb28dc23e45bf946e2b6458b88df0b7d0cfe56c8b17067d179656c8b170c4916de51b8b1715b2237c31c437395b228dc58b8372864b2b6419245a595b22c5c330450b95b22c5c31b434995b22c5c1a4433b95b20cea149cad90525131658b84c488ef2c5c56c85b688bf2c5c394400b962e002c6c48d9e88af28dc58b8ad911be1c4a227cb2f089d0f165978476843728dc7504203962e361a0f4cb171b0905ee51b8ea280c32ca44eb8b3708ae110202fc0f513ad010659485630c2e11740488b4f088100262a78b2916ae0454286851d001209bc434816b0a2e146c28c8b23007201045ab81150a1a1474004826f10d205ac591803d02e2146c28c81db101a201c40780ab0ba617342de85c702f62c7c02f8a55056e1f3c33c88e480bf146428e851b0a1a2d5c137811510d205c40ed8807101a203c05585d30b9a16f42e3817b0ba221340b58b230072233c28b856f0d2617ec0c88b2500b207145ab81150a1a146c03085170a36147428c856f012217942288a2f14f60b6402f40618432156c2bf404180c2086c2e985bd03d21e1434786a9167a2c7c263804109960f14440895a80c32d5c08a850d0a3a233c28b851b0a32080c59e8a05163e1aa4259812d0ab6131c02084cb0b9a0184440895a80c315fc0308672878b256c1408b1b012e08e210dc4b3097a1e142d281e103ba0884264829684071f2c25e806d0af107163548b810081017e02f843883232c8c2b1857f03220cc44eb80a9039a08fc09586d6832322a41ad80a9038a180a030c061047505ee59e856502f605e4349857f0bf608fa055cb230a2e143428d856f0966) (q (ReplayFast.packedGroup 6 0x2c644bf88d1163e0e1c5404b198b92297a540c22f15020882468c88112b50e7e2f38221073e234258bcb250592179c594839911ea2c6a589cd6f03d12bf652d8bf714ad2bae2e48a5e95b315342a38a2d14bd2b2645b87a2952f32ec69f8b1d098a196c41b862e94f70b6456447a586b61e9253ac4a5097e1d442e984b089a7134c26386168e5f2cb4502872e85ef15342a38a5f05ee2caa174c2e9146d29c679c8ebf1d961d0c4d18b2b1d661dcc76389d11e7219d449d8f5d1ebe212c3308505097a26521f4cb2b091614321d0c3a107d1297608488d6890317042404485890a359a527c54716b128de1cf87c1044128be745821a940309dc17f437586ea29324fcc6e30989166e0ee81e104410b0e0ee859b05850bce1798b2893c7170475442e186b60b821f4c09f07d127865bc823893bb11843428436939b201c4ad49b18d0a24fa206c5b5081a15dc04886b7042b084c5b18214935313146cb499d817215124bcc9d7065d23f60c681450eca0882394c2810e522c6c4c189f711f90d0e1a188f51635252626286ec8e530a04394491d9da63b544248234921319f41e2423593ba08d211dcb35047523fe47b86ed160523be745821b1d6523ae10d88288a6714cc10d48e5807205b21aac8671561014e1aa805307d5237e6b28d67039208cc14d48af964222ae440895a904324ec7ce8820913f00e40b548299d7e3ae4414489d95b62b3244dcdd50639214611483ab05c1022604486ae909b0fcc03488ee810f028404380b9011208a2420cb2300760d8419648299d961d0c3b989a313a21d4c49d88219eaa3d9c3f5c71b11311f6e07b8b368fab028c340432f865e2c8a161c1e10b2e0b0c1104045963a06bc022816c85870b0c14b47d396460b944d845b984da16e23d5c64f04351ca63948b1a865f0cc45a5832e8f0f2cac2de81150a8e125c25945a58b4a18d23bacb2b0a8e14323b2c0bd013e0372394c0a30cdd1c267ae888d1ebd1bd61408881120a2de40518238892b281424a455b94e22c7a056ceb51d8e28040568edc8a372cac2de89088a2f19b472a450d968a2caa21cc6ff0c4903e606c8b2a81c32cb457089e08013146c28c8439031e002459680cf163500260048b1d0abe2c7c59088690e12002458e8b210abe2c7c28d8b29163621a42ad854f0a2e143437a851b0872063c28c8b2116360b7c2b78009163a1574592855f163e236459186e510d21b9c5378adb092a23e4394805901f203842a487650e751bd630b84c709961bd448681db08020a0405182388e771eb415147099642201c4b246b596421fec3644295852a16dc75f86670e2910e60048b1d087221a4590451d821a1ad221cc43903b61a2221cc6890e12002458e851d08722c6c39489490a2e14342b78b210dc217544078281056e125430b84cb062d1ca62b78a55149e2d84590451d8a3a146428b851b0a1a2254592471f95a21a42389ce810fce3a0a384c50d0a2e2c7c28d851d0a3221fa37ac24b048a2c8c4eb87868d8b1df4146465d963a29bc350461796262caa2fdc449122117160ad89f8876f0e641db45539642110e5638ab488732cb40ec8b29165a145c28c83990bce169a1d7c8050c2d0a4658e87d50cba1712144c1db0d9100260048b28818735442a98b1e80130a2414880090a36146416f8b1a80130a2414880c3075e00245958b1b0a3614640678784875f201c59040c381862c820f3c45b088e106a061c00916560a4456d8a050512143428d85190d8a079c37386e516360b7c3c2869303b6203421885fb075e01642bf8b231496030c05184610b0a1c4a1d7c51b0a32145c286851d112a2c920f3c6c50522002459582890a3614640f3878505be2c6a0f3c2910512146c28c81e705be2c6a0f3c00916560a4437a81db0d8a2b6c50282890a1a146c28e85190d2617ec59187091636079c05184610b0a110c2a7855b14960ebc389822d04c60b621d7c439147a113422384dd075d1c4e407880d00b22b6c218892913e6141c16583eb081e08a44c189f708fd0ebe526890a83cf2c7c0048b2b101e203402c8b230bf6076c286851b0ade079c33c80a914ba0cb42ae8a4b0c0e0eba384c5170a1a146c28e851910fd1bd628b850d0a36147428c889516491b16144851b0a32033c58d41e7901a10c40f389f28d53286c337c0b9010119ae051858e8c9f39b45928b231cae19b44284291965a0e6414846178d8a2612148c519165a145c2f382908aa70c942a945db8cf2045a2e3c803100a01644bf85c90afd1616228841a8aff22e43ba45758c7a22622b2ca4d047d158e424822908133b4c2048ed48aa71314449865a8a6739b45928e611cea227a25eced31daa21242ba853a8877270449b42dd881e08a214dc7db0fc208aa144c5170a3a2c6c05e80bf14f6098e0848a2e844722e4256419191721dea0c5c5fb0bd21a4a0bccdb504c636da0bac66b135208920b7c399052104f6596838f0fd504ee2308840826708cc115410782421a9207cca550d1d036608a80aa81ab1f640ba40c3870a0b72021c2330c39009e01380428013002459040b1929e08aa056c3ff1d5102a633c89c280c31c7c1e2403d86520cb407c89e28013143428b8b57022a02ac28d8009031e146458d82df11b200f43fd80cf0d1d00f6286851716ae0454055851b0012063c28c8b1b05be) (ReplayFast.packedGroup 6 0x2342be4983873227724acc1e303ca22da17bc39905ed024e05e80898126022234ec9e90d39254e0a2863582860882285c50b0c69253e2f5823c91fb05145a348f7846e019c11f4433860e10cc2c248eb9b7e1bda0dacecd0369225e5a18b1a8c9f2ca41c7864e84b3096456a4853930627dc23f484782561bd2412ca25144212b21bac3750a8902ee2c485c10175125e24b850c8fb7271436347bd898a1baa394c275000d0ad615a81e88e4f1174423421b9d1a086a392c2810d2d1c062f38399163628f4163846101462b940f181e50d0a1a0446946f99102256a379cb2d056e0382357c4a50916038212cc2591b7d0b7628382dc8cfb0c1c2248a8a8cd72ca41c2864f889210fa079cce301e633821e2c4530746113c33e8347078a0c8a1b9c3730c4a338c67080ed1d023a0c3a389ec874311b41d044bb965612ec5b284b48c73219c46e86c88bfb338407a87da832708940c985268887280458d42598cd2368212ac4430c69094e59182e504a6096412a897884af214c4c942559b6a36dc12b82550755173602382d28a4711cc7aa44d3831e2c2421b44bf9d02254c7414379929e0de431a88df0887252437c4005997634fc54b84c5000a1c02207ce5716462c94736866d08710f5641b88c081633a0474186f301610c9e69f8b1d163e354c0d989f8862f086c4b388f680a72c6c05184610bea2c9416488e114f61a1402782fd00a611fa15ece75145d09c657e8a5b0a9a0fa2108c4c31b7d07162cf858b042106260c784fc82df2cb42f3816e827f09c415e412d96521a1406741019bb20cca07fc08f07a903665918b1d0ade2c8407f8189165a2ca406c84bf1656134c08a86211636295c52d84a512b2185c09685cd0202132426588d9081e28f41cd81c50cd62c7c39481db0f6a242c18b8579048a04fc44b803b13ae0c9a0e2c44303da0712193c37b064d103e5968b1d16362364595862108c2201c20789fb12b62c7c140814311f9103e58e8b2b08c22cb425288d90b22185c0808115081e2cb440387291639103e4678b1f0ad62dec595811509a62cb44038a75081e148c30b84b3045213242e6809908060faa221c6171656134c26587b50af207143d78443163d12fe06c856f15f90c767ae89ad1ebd03665948189165a03fc5908e57164634fc47182b304061c9c58e8adf141607a46cd872b163603645948b1b1a7e238c159872704062c7407f82f315be282c0f48d9b0e5606247cd8b2d1642395c5918ebf1ede1e1439781db0bea203c40687fb1b4223245258059114a028c3988ee9164a39b46ed8733059219b442083330e4a1ce42b185711d5211f439e8e791d1e05ec75b8ecb1dc227441ca8dcb1baa0c74327821b1d663b1c76e899308e6198422a863881b32cac31086af16562c7408a8b2d100e29d425f80d91422236434885fd0ada2c7c44084fc8bfb2c9402c85fd104a13f2357cda111921cc439986af151e3aa45918b2b08aa3d3479d8f9b165a395c7b7856d0cda2c7c6e58dd9066615c439b847d0e52203c40687fb00b222947748e6d1baa39e418e8e8f0c9e05ec47546af964a23e447d8431097e129446c82b70c2e010411784cb038a1abc394c4d3097e256c25286f50996185a357cb1f0cd705143e241c5963a2cac08a84d302d6071401c85a2897f2cac08a8b2d0d1e1f2c06c84bf0961103e595835309e212943e584b083132c7407f856f07d2062457e4235881e08d226ac1d90fd10626594818908c22c6a0c4c66b163a0bcc59486af028605140c4818d07322c6c3b284d513a91abe58e80ff05e619ac2b68b2516462c8447d88f916da0fa44ed8b2907322db42b7897f12b621e44428b1b168e13543d1859b16522d1c3de82210d0a2a0404f86af0c5610fc58c83f101220c1c394857693b707645728b1a8b73182422685b893ab1e8c11048298f220e4a394c9d513b6230a26ac5e709aa0e843c8466b963a03fc1f48b211cae34fc47182b304061c9c2b78f6f163e354457e82f31652076456f8a0b0dc607a46cd872b1b960b44399866b16520e642f382c9147a2c6a335cb251cd623e447d8ee9068623246ec83330ae239e439a8829163e0d0c2618da11cd6372c1cc85e71cae2c8c394895b158e10c46c688a51f3a375418e8e5f0c5a39d40bd85ed165e135426e84c905821ed47ae8a4f03923d3479c866a965f0e6451e8b1a962f07bc25648ff88e61982468c48b0af22d62414c461163519ae41484c511fe086a1a1c8810685110e1378b04868725fc4ad40ff96462c742b788d1163a2c8c2a38b2b0a9a15bc1a18afd14be0bcc2528a0916520e643d180ff0ada050c0a28b250cd6088207fc56f163a2c8c590854716562bf42a68a5f094a281c594839903b203fc58f839908862c9455c8b1a81ff03fc5928ab91635234656c8b2c8cd708bc02c444391f625fc46843438a9a15bc52d81d90ade2c8458e8b23162e23e447d82f316520e641a1854d0ade129452f43438f462cbc07f42f788c210fa07fce571a7e238c159872704062b7c50581e91b361cac46487310e6636842b7854d163a2c8c2a38b2b11f223ec58c86e51dd20e642f380ff1ede0d0c56c82f71cd63e742d5848102723aa47a68dcb0886376445283331baa15c418e8e791cbe1cd43168e7508fa05ec75b8a7104363a2c58d837d0cd52cbe2a685471656))) (q (q (ReplayFast.packedGroup 6 0x229444d8e5f0c5a39d4189873f1346034c666425b963e2db40ef890b1635077e52681cf86f60dd2069ccbb15be34fc3718d8d1cae2c8c00286ed16061bfc10d80d30701066603681d90bd22c742b7827105e6031c5948427065e040c5d38609164604e459287c106c20dd458d80bb8d0a049c485406d96522e9c2b78b1d04e20bcc59080c701b20ce4036805904622c6c34284a10f4501b658e8b21018e063c2c880d9067215bc13882f31652109c1978ba70c122c8c3ba8139164a15b43e08b1f03b228cc455806d103e149c36b8195033217241a188b904b60d6c1b080bb0bd2128c0ef890f01221b0c4e283bf1272073a12dc6851635073e0e786d083bf04240ef82190b6a087e12e825b115107be01080db812e0202063cb2101b22c74594840d01b6031a0c9c2770779036e35b8b230ade1dd457680db03b2219c2f4827111f623e4563863916361d9c10f8a7881b72c8c3ba8aed03b21adc43385e9174e18242b78139164a2e342b6855505ca09a458f843304e22c6c52580db0c9e29342bb85731216271c0f7812b09960b842e785c7012e263c32b88bd0dca064a10fc3bb14a1031e2068b29163a116c72b8b291b9610342618da11a7e238c1598d8d1b3236b46e181010ae2002c396844f163a0364590825f069639ac73c87351dd2076459187750bd22e9c30486670ade3dbc09c827105e623ec47c80db033635440638d5b15b616645028ad9086226643118f4d12b6087c5778a6b14ca32ec140887b118611bc56f8b1b199a277c25f86e31d1e07a4002817b114a1bb444d8b031cbe18ec37f8a2f0c4a158475a873f1d9a3b844e8863106e611244fa8ea90ca624a441284ad0d5a1c4479c8a231dba28d44c98777083e1612063c56f163a09c417980d91652103412f834b1cd6199c7b78d511a7e238c6ad8b1d164607643f58f391f3a395c6e584c31b420acc6c68d991b5a370c080857100161cb42278e790e6a3ba42f48b1b199a292c14986e303d2229444d8e5f0c5a39d40bd80c70c9e3aa41898cbb000a1cfc37689a316061bfc10d8eb31d9a034c501445b963e17a45b681d90aae2e9c304856f027209c417980db149a242c58d441f800610ea1b9cb23065e0ca4158810300720dd448583b109ba049c04f89d883372db40cd85570ac9036e5918447087e036c19740d38c4a0f541b940c783b217a45d38609164604e420f845b065e040c526890b09ba135c0938297072616d42c78b3716aa031c069809d04d6001c11080390d560564194434b96462e9c304856f02720b94134834b087e111c138892d0aaa29342b681d90bd22c6c485812b0a4e0a0417f425f9cae2ca46e5840d0986368469f88e3056636346cc8dad1b8604042b8800b0e5a113c0ec8b1d16461dd42f48ba70c120364333856f1ede04e45928e6d0ada155433682e504d239e46a887391d1e10cc6ad817b1dd22b14327843f0dc63aa422381e9149a22946ca889b1cbe39d45178eb304be2b6c2cc8ad9138221040c08b1b10da242c79c84cb149d097e592826916461dd43f5825e90db39b472b8da11a7e238c159800b0e5a113c5918b250cda1ce46cc8dad1b8604042b88e791d1e05ec189873f1d9a3b844e88631197615b46a88b1f199a00143768f4d1606161420789ec830306040bb89368b8f2c942aa81d90bd2292c48585cf09ae025c2c78392881b2c8406c833916522c8c2b78b1d0eea103413882f311f6171c58d80590b922c645358a6512b621e44118885051a11bc50f8a23095a112417b440d963a2c845948b230eea2e9c304856f02722c945c6856d0aaa2c7c44081d912b62c8c59282e5163a2c6c232864f086610fc22385e7149a207c051852707ea015c2068b5305fd204e3b38a7912b60ebe40b881286731b941d7425f9b523ce47ce8b250ada2c7c59182e50cda15547368ee91b962e9c3048e570cce04e4327843f1d52111c189825f0e7e36fc4d1889b1cbe39d45178eb31d9a280c2078b030dda13146b28d67107e07443848f4d0ce909a659182e50672107c197425f9b6a36dc134825e8fd7122c52785bd098e16aa036cb230a8e210403643819f3a3ad41c08ecd13c60f8a3bacb2b09161dd2242c4851ac919863be852680db04542de806d11a10a6e6b2829b1acd161649d8f550eb23d047a88f690e36114c1a3832312120e8c7b18f65115a0c7438b883f01da0a5223cc4730cc23d5422a8f670eb21faa1d2cb2908ba11e2183cb23060e0e942c24733938e15da1d2c339065d05d61d2886c82b71b9c0ad8174886710cc594473182be059c4f943698e620da2168c2d106d117b63988732889f0b443994347889e0d1a19bc44f066d05ee0bd85ec8ac305ec75c431382f63ada101c31304050ace15982028667376c19941e99ae207a216dc2db0ac1134e1cc84d28fff2774594434386862c823aec7ff0eb90bde17b8b28948f075452e47658eca2c6a240c4811659079e0f38b288aff25a42bf45c582ba1712505cb0b164528065bd8b1c93f7056c58a483b83b220ea1fec3fd0bea0e1422e809b05920fd23a2c15f0e891f0600887c08da7059436945b98a9616e24fbcb5116511a5634a8b2a9167153452342a1891a0a82184c0e7061102b605688b287cb0eac06583e493c7278c50149ed93261c4476e49db84de01b24eac09d01b923f617888fc935b) (ReplayFast.packedGroup 6 0x3d3423c421195be1c8c6ad8b130dc613141088d8d0bca130c37b435b8032006c00e85ce84bf18f42fe825f1ec90c7e3e4853d0a5901ee03d82fb165109e62f483e28353044c27984b4829b2cb456d814c80f701ec2448686829b1dfc347413f945612ca03ecb29074e143203dcb2b16461aac594807d1636119402a8b2d15b6159c164835906b601ec58d89fd157101ee34384a5093a1d4403d407d9636119402a8b2d15b6159c4b5867d025209dc03e84a5093e1274347818b03b6262c29c866907560afc1ac407d965a2b6c4b5807d140a2c6c33e827704f204a402a8869165a159c34786930316076c2fc84b71296262c09f82370a72092c162814d013a19a41d5831f09ba1e4c34181a901ce1f6436a431f8cca0cb418f84470a611ace04f82368b0b10c434740a181421612355c49b0d0d1a76541869c8acb1844594436b83b61b2205ac35b06c202d2130c27f0669090615f835b06b1087e2a2836b149905360a380c58f1606a205ac261043d01f603e82fb165101f65948567163611b402a80c50d0e02d42528565165a12245958adb164601ec3a889fd08da02d4164849f06b21a1418587fc80f72c6c23680550ace028c13b844301be0534342807b00fa09040d480510a891a0643486608cfb2cb440389e48cd32c6c13b80550ace1194342814d05a606fc58781a88cc3237436441b9837208a232bc04b06a117c6342843e88c726e459642798be209e423146538e4a0372318ca6914c518b622a8f628c4f08a41d5804b06b10f6e13b83da8bfb3d3422a8856895f12bc27444dd829e1372132c28d0a92039c25c426184ca09841144387823a090a0eec1dd070d175e2f386268b8f21e434b45a78a1a2ca22d0c9891eb916162f48129046d15fe2f488ca8ad3219456386c8818b02dc0628358829b2c6c0a7814d04421a144ea456589361a1a286c465168113760a6822089af2814498423f95da1d9c4d986b710ce04ac1dd823e866736fc19943af95da1d9c1d78a78892f125c59544bf95920882248c4a514ad07c610681f107c511ae1498ccc83e72b7c0f944699d1e05ea22dcb030cd2066220fcb2d0916179c1f141f38dd22c4a069c1f301a5017e0c7805e881b1d9411043c585b224fa15ecb251cda19b415e43bd875a06021c5c089044103e656d80f8868f237455a4323868e0c8a0daceb303690e060ed87fb0b4d0dee0028b2b09222c7429b850c860f0e6418343798bfa338a183c461060d0dd676e838a815b02b41c5437390ee39e21b8cedf07150d2e35987da867b338c27a8ce084c705241314337809e1aaa183c5eb123d0016004800485c30cdc1b8413d9cae2c8c517821b1d023a0c1bc86fe817704f45d980ba84e3024439940fd81fa2cda134ca070afd05fe0bf8b1e84a70a4c37141e79d1e0c4a0c8c38f030311244fb4175873209c209cc3a7078102ee1c7846a807b2c7c02c892d0cc1001606c806d163a09a4590803d04d228142b78b21164a2c745918ad90aaa15a406c8b2915b624c42f485b903b20b8400284d712162c6a002cb2501b209a45908b2916460b940ba8adb140a24c42b485550ade2c7456c85b905c207642f4806d1636119448580bb0256049c002841b1b1a19f443387fb136622e446e8ab0800b01b4592856d163e076406c826915b6281459089310bd22ca44a68ea9164619b47368e571a7e2b7c3748d510dc607a46d08ccd000a2b5458e856f15b22c6c6e5889b1cbe39d45178eb313820b940ba85b90ad2155412988410cce3dbc342830703023ba40f38a4d121621b42658b591e7100f656d8a05126207645918b290b7206442f4856f15fa2b6452f82f311f610c44cc833d1636064421881d9164616e42f481390b42128426b84a30d0a242c21b824b048a11a401e803904420ef4140895a8273064456d899915ea10c45328a6b03b217a4502894d12b621ec209846f13be27c432984ad1252288c1468777027210ea19ecb1f0aae15ac5b6813f067a17e4140895a867b2c8c12581df12f104e630e813885c3092c12287d2832323e40c8426984d22c6a138c5e70b4d09a659482690942128c591806d163a09c40368b2904d2128425184a5164619040964271963e23f41d387fe84d301b40b78b2880db1464036425f9e721c5a108cd8d1b2a1bac108425d9d9a3b8212dc0a31349093e3428680840b3d8c1e241e5891616f41c941cf8ff6236455a419b8bd207641c98205121506666c685e509862c0a0cac8fd0442064e0f2819282731d2435f412f8fde22aa081c5c10725034e0ca897e818f175c2da85aa80db031c590806d16522c7421a8427065e219c0c78b230ade1b2434581db0ff61fdc3fc87ef0502034c02c827081a717a421a8ba70c1204e459287c106b62c6c05e80bf01761a143c881270b5608dc09780971152093c2e7406d818e2c8c2b78139163a09c41798b290c12109c197810300da17a40ec825b16362c742b7827105e6031c5948427065e066419e8e6b11f223ec03681d90bd236847748ba70c122c8c6e58b2101b23dbc09c80bd017e292c3c880d302062db40cd81cf1215034e0698ad908620624140837281a72c7459180bf017a1e440ec85e90fd60e4c2e08ea91cae130c69f88e3056636346cc8dad1b8604042b8800b0e56113c73c873508fa3ce456f86e903b2199c6a886e303d2)) (q (ReplayFast.packedGroup 6 0x42a4bec39914890f9e24483e692f32cb42dd848b04f1255e2f4848b12ad229e453822892db223c460423793c208da3e9ceb30fa525364c9894187fe3b7244ecaf9113909a647c8268913b25ac502889c85532cac24582a8927f0b2423683f485532cac1148579055124e60328228926f00440078057161a21aa49ac5f514f514763e3851c925709bc370491f965a126c308816e9207059c0b180e7022a28d459544b796460bbc25b48f3831e2c2457448f196022c8a468cb090fd9217659688c701c11da616487688cb7051c43f40c395be030a047c5d1011d18de31b865b163906a65958a77170e06a23f8cb2905b21ffa194c9f5055a0ca2166c5bd059a2cb2101c2031aca0acc4718d3f1a7a2dd46b3452f965614bc546423f8fee08fa1d7c7f1075d021e0eb8086897f0b6425f419b83362cb2422c1d910b9041e0838b1a8693048448580a7108908461a482108df31be4590468192fa2c821e2c6811641003600683c4868f0d1c590403d925600f2465c9831651056e0af815a87b70f6c58f420f90ce083a262c869098906a60d48b2a817702ec596434b86962c9a0bac175165906460c88b28839f073c590412f825e2c82063c0c71659040e0818b2c915b14f456c48ab8946078c46b469b965a1a6c5fa868e90ab215459048a595962cb2052c281014921d64be8b208d3b21d434e41e583ca2cb219cc96d067120464088ed29133007400c80dc911f008c00f80dc910f17d41f543f98b462b8a1e8cb27054a0fe41e846198ba62b8430c8b27175e2bca3eac7d51635096e12d8b1a90032c6c13b887284872674121435785962354479434d90022c8201bc357006e0d32439cb1b0146286a3dccb2b022a1ee23a4cb2300761d22353ca05166506e635381b881b7292c1ad80db0b9d1ee62a3863e8f1b1e3458e45698ad22c823a4c3610f71030e06187488b0b16145964777964e0aac26c429985322a1a3afc7770ebe20ca436cb210ff62ad2430cb210ff60d1a083c465020d15d67b18f9b0ae913962748b6f09c912ee44484f685530aa425d424784ee2c6a088c2470221204676a884910211de659088ab12b60a04481475b939a2c82109c7790eb5023e047821290af14f44a0421783b2293410b45f1965211942f848558d162f6c27e484196e2067a3f6c18f087d1fae3f58b2c869f2c942b68055069e1fb241ecb1d10d2186a3f5c67d17f222d21dec3bd16510f8e7cd83e28fb71e4415f83d88fb30eac05a8215811e08523e9cecd0e86268c3a9871d0646018438d8f671eaa24ec4e8879387fe3b823baca8910e51d266a88b1f163a34f433f89f88e67299c26f47179396273c59c470d8c222ca215dc29905751bde5958229054e0f7a36ac3bf0d850846108889a8c5b242438c862d07451b4676f8992870f028c3eb437f848e0e1a1bbc03f005e037a0efc2470492077c1bb837f04511aee5928a4b0d5708a41d582bf05150d961b28a4c8d472c7c3c58229023e068a346c12904ee090a341c2cb11aa2a92025c1ab035e1e2c160804a8ce72a7c2ca46698ff608943bf87671065199643d888908dd18f613582168af72cac08a857a84f309e4596434f97220d3a032c07300ca0fba233cd95119236bc41e41b184de076c36441ad831e10720c4c5f507e9050616c88f2820f2c6c1108685009e06fa03dc57904521514083404596362ca403d896b1652201c5958a0517e629fc58d8461008a27f430f864d0a9a2c8c0a0864d163a047c0d581a31102256a0a0c141058223ca0a0c1ad12d62ca458d846113fa201c0348099058e0fc403989a5031222040a041ad8f5e08a203dcb25059201ec5144095859201a203dc2e516450116594804508c22c6a022c045164a14842948511100e1be458d807b171e0b0416381410036007c08f81ac80f72c6c29085290a2225c44b589fd17e6025403d801d0042035c2748a7f142228143408b2b163a04541a98b2280f72c6c4b8897312b60a04294851112d627f45f9807b00ae011c114806914fe284452a8a0511b21f3c3408b2b0d921c1437e8703163a04543868b22835b21840d1414196362ca44b9895b050225ac4fe807b00ae011c114809907e201cc071818f0d0a1d344928231122e09bc58e88c700b22e0a06bc84d0af228b453f4095823e068c04a84e480f7069c03d878b04522c7402888690e9a030203dcb1b01320fc403980de808b2ca429085290c1e2e64305851112d627f4403845d059201ec58e80d7140a2cac58d885500aa0d6437c895b022a0a040a08467008a06b40d8863c81af01ec5f98b2912d60b2422e85210a522e6428889fd100e14c453f888700d2142444780d7008918f604c840307e1012e4268508808b08a4025804506b111de07680f304510966530868084232b7c3918d5b1626365c23b825904211276163849d126917e616388f28acf1c6c44c453986361a8a298c6110be514362248b28834b2c7c0d2894b0f15142e5378a5888f327f4594847913ee0c0434244dd9b42142a0e4cb2b091215e441c41c183b619ca0dcc6bb0d1903766b28d6703922c7433f8b1f038206e2052c0a501b9083e1378869041d020e05380830471047608e8676898b2c74137811502d512de591844911e1127e0ed87fb04290b4e1c78a4484eb2c6c2bc8809008e09d407782d288f32ca42308ae887c7) (ReplayFast.packedGroup 6 0x25ac5948b1b08c202144fe800d148a01a416381a0801b096c4b98265164608e458d808513fa0694006859909421ffa006c973010a08e412d897104ca069458d896b16462ca447e8461158227f4025800d031a1d942fc8220801b2ca458d8461001a17e40a2400d96362ca447e8461001a047c0c182290eca02dc25f400d96522c6c23088fd0d721c04273894b0342232c11082290b3e162c04f800d0116029c27f84f901c60fc404880fb1136256c31e863910ce0eba025c96b13fa2ca458d8461010a012c4b9823904b609940d28ac117e6069c02384371636011c4b589fd16521184042804b157a096c30f8b2311fa153402f8ac117e627cc1798509002a0b1c41887a3073e035c065808b0a72279a284c96b16522db458d808511fa08e423089fd119608842cf809f048510de31986a30582035c2844067963e190c118881f16460b1c16088cb0d0a167c4ad86f9120a019c09088730451103658d8461148a026405e839e834b08c40928143094601644f981a484cb2af412d861f0a9a08e44b58b291636118404289fd1656122c59188fd0c42068421b8a450b16012c28f86f7008e262431a81a6834307743424145963611840d0804702860514206425b963625ac4fe8ab9164908e6560828112b502be092810480bf017c56089710789017e0578b21164621a40428abd1582017c2f5859f0e1a187c3b8879b05020a340958823120d02be592896b13fa2ae458d405f80be1b22042cb290bca2c7455e8a43164a1c343268b2b16461f7430f86090c1a162c2c9859f158225ac4fe8265124a08c43cc8b1f010a21a459040858e9a2c6c051830708c21f5413b825b148a1a3433180af01f6021411c492592e22b041e28b1c8f3325943cc86c484cb25c44b58b2915822af458e8a430bca2c94386864d16562c8c3ee858b0b2616642cf83c5124a04ac13284d1103e2c6a492cb23124a256c0c781a90f6a0a04527c8730ded179658d8b1d158217943238b228bcb063c492445b8bca116a521c96b13fa2ae458d4a358462231a35ac8650d6926b61c889ac8bc722043ad44dd96520b94327432f93160cba24cc4990a35116e22d84dc84ff09fc2f1860d066910f65948609089610f232fc0ed01e6197c317462d96563cec7a088590e36114c31683228bbf1b6c2ef89a492830bcc4dc8b2289a7134c594410b8f92042a221cb1b00aa110a1e8cb27070a0f42420cb1f0ada04a451a827700aa210241acb1f04ee20d22e5c18f0dc1140e2f385ca87930e641e444af9d562c9c3888940852f12bc14b43179eba3d7c52185031aca359c44c811b0e122c743f081b3163d0af615e8317145d278e59683990c2216c224ec49d13c50e2e16c838a948b2c6c04c8065134928fe59685bd0916076413c4a3d8b821bfe386849b0b65086e517821b16621bfa51acb1f00aa15b43784a33817e2c6a18dc31906361e321ecc2c507b1207630f8a5905e60b5a301c1db05022074301441f965a16f420f4787965600543c341e1965607842cd8787853e1e1a26ccac71641105e593808d09b1104620b8411144d28b617786110a5926c600a8013136113ce0a38023003e006c2af86a289c7048427984e294570eac1454a2999c633840768747155124ce2b7805712660b5a4fcc18f09f927de58d846101c5279e179843e80e32c6c4f3809700e127ce2b7855f15f90a8e58e8a6f054527b647e8220833b21040ce45179cda2c941f687390a2e15c24f5c2a70451160e2f4858286f72c9c4f5837a86cf0d9c1b242d7964a117416b49eb855a15ca359c5f715f21aca480c461072e107238fcaf10e3d1cde502861e8e6b2c7c6a8867f0fad1c5e233810083a717dc2c986988397074c0e586d88187030c37640678136019c11e46b190c621bc59c43b3802e004459684a1076513a642684e889e31c5c76943ef857e13c427241dd894607721f6c7350e6e2cc473c42b987de1ac2064c2b9150e03241f646e395be1b8a44dc6090c1a2cda40fc39914791bc658f812912010fce378889a816f02dc06483f28faf356c589475f903a207c293416782ba058c0b3880d0ebd08ee3eb823a93cb26d44db86bc93c7098c110470f8e1e15124f0cdad1b850fbe51c8a3f1671019e033807507dd046e3f2811a93bb29bc52f49d994de297a469c94311a5275614e84be876f0edc59646578cfe2c7209cc13916590cbe59283ab0ada195c45342a5854a0cba4c1c98316591c5e38b8ed4939f104c40a8a9514bd21fe29a887e8e17153429a8a5e86630cc42288b23065a2c0438547d39f361f4a324c2ab0c91195632a8b0102d5235e08688d6912b126c44a47798ef21a8a275c4eb1641048e0918ae488d70484273432788d60c9a2bdcb2b053e15ea4e6c5f511a50f6e58f814f009a0f6a2a7c54f09da13924e5c28105fd0f262f383c8931b22044c6486b8042008c59282e707560afc2ae828a902f052c17a886a84732cac2458809097104ce59087fb10ca25c434b828116361dbc56e83050d6e0f141dd8a0d13d629fc0958817014608e2038c0710471046e3f1813301b903f608d80fc930728144c144db89b6000c40849b99652118433546618cc22c823bfc77f1665225629e82e71129222e2f383891115267659689710299009e181802693132c6c04f8a1a93072b7434d431f85de0c7a085c2210926))))) (q (q (q (ReplayFast.packedGroup 6 0x24241d185fd1e82264c76e8711081e135403d40af8ae6216c366407b96062c7c6a8867f04a6252202fc07b00be2c8c5928b29031e1ad202fc07b101a237458d805f12ee2c9c56d88b90bea2c9c25689c7164a2ca40478399015d05561248214815f028c49f408f934e118a03dc05f100e1fec6c68ccd01960acc050845f01ae372c08083691cae14e4591880d11ba25dc0008b1b11b204d47748b290986368440781db1ede016432686430c3e1dec1348d3f056a2c7c6a98a1d144a2c9c755884104a636540d988fd0252062c0d3847d1cd6252435c87c51316292c3c88ad31606397c55788111f3612bc31d82bd1d65017e591880d11ba25dc0008b1b11b22ca4403880f03b62cac2a3811500f6190c46a8b1f0da609dc47e80af025206545478221164e1acc04780f900be1e9a047c69302521aca03dcb23164a19b440387fb1b1a333406582b30142117c06b8dcb02020da472b85391cda2b4c2348b2905ca2c6c2328b2b0a8e3cec40688dd12ee236409a8ee9031e130c0ed81550042092403d8b271d52079c1138f9b0866023a0aacb25108219b42328e6d165604542a389770af2055401182bf052e0a9c428856f09622a3c1478a570ba62c5a0aacd8d01960acc050845f01ae04041b4853915a611a479d8b2b098601ec1148ea912ae079c7cd8226811f2cac55985bd07d20f1c24f407b8a8a2cac08a808f15f6069c03d840702aa058417e8336852f00840118641086d089e22a8da11ede19d45178e751cbe2aac6d48d950fd2083e6a886188307079c1898137966239d209ac135163e2ca4407880d11b22c6c321835b164504d6594818f100103f62858b2a81cb1fa458d40319636028c01840759636013c17f406b85921224272806b0af2157458d846d009201d417d8b2880eb0d641b08b2280d7026c2fa8489059215743b48b2908ba01d4035806f07ea0b64072407596520bec2ae84890ed20b242fa8b1b0ee22ca458d88db08ba0bec04d80190aba12243b480670592153c03a8b291636236c59085f508ba0bec00c855d059212243b684e50ed2224403382d9072e0e6c05f804f020e225c1ac847f1396089c07e860b12b6106c3fd8137162101d60c48075026a2c8424485f509c6063c3428183052e083c30186c8826b225c20e843f026a100a3b8cb2d13c60e6430882970259039658d80bf01c907064d4889309cd060e27e818310aa07023b2c56f153a2c7c13b8129008e06720b2c2b70f75058e0b18165101e0f12387c2490af21c3a397c2810d151cb659584890c2d1c8e59585370912185a262c869163a14dc262471f8f1608a401f816c8cef028c3f48b79116104661c28b2707320e7409481190bea1cbc3c281db0ced046659581290bea0462254c1db050213f20f4c4a9162607a451d86e28ceb3aa45938f4d0ce91c5e28f86f6833b067458f441188221e2a376c2810afd1bae46e85c48dd318444ee46b98f7a130c55544db9326136c76e46b588ba0b9433544e58aba1392353cb2715da1b0a293c0550a4d0e862f382c90741160e0f185828c532374434862886cb2cb42f38480843f087c1b78544843f0d9410f425184e6094404b823c895f3ce47558b2703ce10e439f84af13463b343c9899313a223fa351c8a9051518de2f481d9147918d63718948896b12e45c384b48c67153453784b88c4b36842618da906650a4e1498b1303d228ec12946198196356c0f487351a7e094a0f9cb1d1a7a19fc0f9411d88be0472091c00b0a121cac464812286273a4418945619d2215820bdce9102f517967478560867f0cfc31243ed90ee0fb22b8c8771cf514e62b883ec8a3b15c473d42038406366a159c2b31b3114261598d9a80170acc00544f98c6e1baa279c6370dd9139e31b8d9689532b7c37444a795be1c8a149c2930dd105160a28b1e88f3188c40e438b8d0a0e2a235c01513a910de4538b248107020c2354425891221fa206c2f1126d0fc60ae890287df263459043af802614721cfc619165502de05b8b2084ff11c413f438792022ca21bbc71f16590c9e0ea88d686371e945914303940a276216fc16513390b46245884484cb17dc1c3415b82ba056a12dc6a7165902be0a180ae84731ad459041a7817a26b20d2c39b136106862798b1e831b00443c34167941a059a013c0bf004d060e0c7892a816f1b9c48a40859aa6080c15a80851b960b440808327016d0476395811c82470404168411d8e2e0b4207dc4a5140a0d4a06bcda109861cb2065c2930e4503262e4864c816f366c6cb8658814f281432640a19b42130c4f0408b82520462042c00b1b361caa033c48907dd017e2e985bd1149012e13189cc801b0ddc55381688013002458f800d0e1a08e44b58b29163611845608b230c8e1be405e80bf03b217ac05188d2801317d40ec800d16360214590805f13fa012c09180091645012e5948b1b001a1c3423c823912d6021456089fd00962c6c2308303084a1e0c522809f0cc6047437c84f280970b7c09680bf094e0324206800d1636021456081470abe1fa44578778801312a400b80130e1a2ca423082ef063e06b422086810012245c137831a801b2c8412d823912d62ca458d8461157a2b044b989fd0bea019c4b9896b15822af458d825b0bea08e45948085001a190c1188b2311fa207c16388cb0442167c37c80a0801b) (q (ReplayFast.packedGroup 6 0xbbc0c044258f7a0e8a20dc7f70d2d10465148a2e880b26a431243ef965a126c308813887a707bc3f781db0fd22c6a0acc159164d0ef637386e50b9105662248158802b005c00a88b707790f2e0c786c88727119426e402f886622e4017434f8c9a285c2758a0711b90cfe7b38e5f1eaa060c4bd4335855616ec54f432b8fc618ba18cc1e516550ad672f818284fb0ad43304159964e0aac2dd8159153e104210dc63b043507be02b886700b5022e2fa808a83a32c6c2bc80f104e9070e0d686c880b72c6c051805b0d9106be2f3848b0b6106ae0c786e70dca134c32386f2830715c40c140cf96521844067418196520e140c041738d0a26e20b0c1ab035e17745504159964e0aac2dd83d282932c94164846d069d034659382ab0b760f2a02dcb1b031e12ac329405190522cb2019c01903dd007600e8b1d00762c8a017c9690ae500b642b8b22803b006458e801d005a1e2c58f805b005e03440198051153a14442a68a5a80a32ca421a8427065500ce5908161005a03440ac8051006600bc0b98b1d119e006400e802d0f162c7c54e80d100a20744019802f1636052433c86df0502028c06f4173831e2c6c27e82810146037a0a4c80f0862059400081490d0a2ca20b0c02d01a22c7400c801d0f162ca45968b1f153a05cc0ec83b682b3006458e801d0f162c7c54e8173005e2c6c0ac854d038605845958a63140a2cb44558b29017e076409c41c3953a296a0b9c4a502e6233c287854d14b105ce252852514ad034600c8b1d003a00b43c58b1f153a00bc47d88f916523ba406840ef894a143c2a6861e81a3395c00c8b1d003a1e2c6a88d3f163603cc66688991b9632ec1088e5f163e063c2a981990c76238c149850904a626a432c81010ae2006c02f8a2f0ac2002c39585ed0a72014c2618b2107de36846c6833f1d6a3b343a180bf017a2c8c06888ad0862256c14080a3001903465968f9d03ca07643c88f390206268c5938ea914063dbc3088263027100b60178d3f11c6002c66682930a121cac58d80f30036006402f889900062c740b98169005a2dcc2168f6f16563ce42a6861f094a28145038a09165a3e743b28afd00b223ec72b8b291dd208bc0c78cbb1b960cec273844f0cb2040429c80ef1b963e747a684a51e722cac00d801900be226400183430aa636341b083930206095472f85d3164e3aa431d857100a61ab40f38a2f0cea034453840ef963e354c420814312a6084473583a71cbe2b4c2fc8e7500a628bc2b08103094a2c9c33a890f0d5a03467af884b076a285436a402f96362c74017842502e605a42168b731656153430f84a5140a281c5048b2d0eca2bf4179805911f62c8c594864f0a862c840688b2d0c9e2c9c58e8b290a96150c2f480ef01e207640638b37113609f420d833507520c6400240d188fe011c58f8b1b00ae2c8c5968b2708661ab446e890f0bd2000c018828101a209f425484fd038e0d0c2d581c303fe163c4948405060d10b658e803e884b00cc028847e807f151c591402f805e00fc23f441d89e62c0c72b8b23087225b459f44078a6a1dd452c43f5965615e4396420f82ba057c31441c19aa22c7c107832503810fa62f98009159909566d084c304a90f1e26d8f408627079c45183128747130c55543619b1a1ae219bc2bd1645019e2ae806685ff29dc55d423d8502220411e42fd879e0e141fa42fb8efe2cb217ac0570a4d02ee596859b017504ee09d8b1a856b235436942978dc625245818e6b164a10e45148b3e851f277c3604241813e18aa113c451089215ca10ac3d10451053e17a814f08490656279894901da12120bdc56d00aa11941204161963a14dc4674135963a051c29e87ae81cb3d745208f5e81af14f451640958bce0252065cb2d085a1faa058c0b1164619b4592405f955e2c8a029c469026e05ea00fcb231652201c02f85f501962c9c00f8b2b15b62814407880d03b6237458d89711172028c3f48a4b08c212b458f85070c86014c2e781270f6900de0f487351a7d007e46c880f101a007c02c8b29006e0d6c58d4037900e017c2fa880f101a007c02c8b25165211740cb80cb031e076c58d84430146292c58f8053091e049c3da89d312161f0c52f870b104a1c3a00fc0d714ae15bc02f8b29164a0b2440385f503b611741728037003e1ed40938052806f00dc21b85790242138206bc807101e20340ed8643163e0392065c80d101e032c592880703b62c6c3f48b1f11b2190a065c05f00f62c6a047c6b5165101ee16485f508da2ab202fc18f101e203459488d911ba2c6c0008b2300be2c7403d808f16462ca403d805f163a063c05386b51649023e0658b2b0892069c02c86430c3e1f7452b856f015e0bc4047854081971ad459240af965608843e3810d0c7d023e58f804d00521bc203dc80700be2c74591880d11ba25dc58d88d9026a2ca40c781db164e01ec53780a70a162b6c45c8623164a0bcc4e085f5095a119435d89c5011e262c21980af163d01ee40387fb1b1a33346e58b270cce017c69e8b1d101a2c6c46c8ee9101e076c03d864301ca2c7a03dcb2b08aa3cec06582b30142117c06b810106d2395c29c8ea908fa3d342618da1052636546d48aab1cbe15c45918f6f164a39b43d5866d1cea1584759873f044e3b344d18f9b1dc21d4c4e8893b1eaa3d9c38d84530646) (ReplayFast.packedGroup 6 0x1154170444b8e7e28bc4d187531d660ebc12e844a85ff142c52c877505fd11de39e847688970c8c4e8844a89c30ebc2704205960e3d9c38d873f132a268c7a084271ea20812292c9bf102906d67b387ab036a2c1a264c4c903d114467a883931ed21c6a287c29f0b2913fe5958a070ab113f679c884281fb129424580fc89f3268405d44f780a626821e3cf4d1ece3da47ae8f5f10963d4428283c688ef268c23b44e99656151c38b44e785021a5a272c4a5091622d2271c3ff08d71cfc12e834108d511361d7844c89c310b419144db83a2173226ac73f04ba1112264c87d0fad12d61c98322893f0f9c76389a307f21d4c4e8882088972c1c22544999ece0c8c38d839288ef20bc23544739cae14e2238c3e71d8e268c1ec846b8ea62744229c3af160e1136191844b9ece10b2222c9a313a20b863a98b07075e3d9c170842d8e3601821b6cedd06d9109e2398754883b11cc7ab441b92761d521fccecd1dc50f9e765874087b33b2c771400b80161caa1d7cf9b0e390e7e7cd872080c33e6c030439d9f3a1c721c9cf9d00c10e1e38f8b1c86cf1c3c595424f88362c8200bc01708d50046008824e866b19245934327866a2c9a18cc393165106be0d78b2c843f0d9c10f416382c62c820bdc2e502f50c0600783ae85f72b741cf42df8dce251a160c49916550af625a8b2a854b178c590425b84b613e2149c48f064d09860af82de82b723ec0ad425b83d2139a108c8d90fb90056178801483df073c3dd41e389fe22a20d5c4a107b103962d080e512462512062c05504ee03140c9c129032503163ed81ab025217a42b6814303c603120d5c79107b208820d1c88509ed053659184490549008e6668023052d014659681a70b820142099cb2906020e1a06bca2f04b60af2038c229058213a202dc47104c10116108804500b61b9411c405b9652016c06b8b27042201c4595804502662c8c1778b1b0ff6068c0c786e7019e05320d1c211047201120b0c4271651035e594838500b6035c47984491645035e0228239042102de13b8676808b016c58e814700e22cac5948b1b0abe08440228b29016e016c1c288f308922c8a022cb2702c2063c37386e51646035c17d8647008a06ac33b416184221fec43386c8816f08443fd88670d9101c6038805b16522c6c10887fb016e05840c78b2305de26e40678b2704ee1b943fd88d90de607bc33b416180e208e4108407184222ca402d8b1b08c2157c3fd886700e2016c2af8b1d04222ca40a38b1b08c2178c149818f11b2058402d87fb028e122458d84610abe2b8453f84d50a2629143bc4161964e0e14479844b088a058409481a280e317d409481ab0d92063c400807107cd0a4e10887fb10ce1b22108cb29123e016a0fcc281047d04de3f187e508a5044675f811080bf2ca422686090881016e02d8b1b00be2ca2088c77301763b2a073cebf0e821cf476583ff1d520ad205dc5e5026e1582042cce30e96338202dc05b165a021459481290e0202ec18c408581ce2c9c1ff8eab02523d3402d8b2d16520e641ce8f391a7e238c58e81b31b9617ac7ce8f6f1d7e2c6c66687010146118440f830711160a4c65d87ef115e2adc3ce82110a12354c04286e31352196408083ed08fe11f4765873d1dc20d0477489d112763d543ac85671ece3d7418e84c91069039e591839d16562bb435b88671652016c5968b2502520e6458e85eb16361c0413b80a308c223f43f785f90f421a341dd80e703f2007408843d7953a2bf2127cb1b0146118412742119a7e354c13b8b1d0366372c0ec821106fe11da1cec05b03ca2ca2120c0bd04810d3e6718ce101e61d2c48e4305965616f425586f684b733341eb40c183a2030205dcb250fde0d3a00ac0150175091e59683990c42166c20f42439cd62c9420e41ab84ee2c6a02dc05b1652017c58d411987320e743c2405f8bea0b2408c88f480b7017c58d81ab1652118405183850bf21fec432805b0bea011c0948277009a04420d5cb2316362c7459488fd00be0e1405184610bf2219c13b85f502521fec02d80470223168c121405f964a2c9c088805f1636096c4b98247164609dc0538b2b0c3e06ac33b425b96461fec432825b1422283c330425b9652029c59581290c3e03840d58700848f23641824111964e2c740888b2b16522c8c1238b2716521fec5708a0507d2096c0948701104e1d6a123c867048e27f43fd8ae1140a0fa42fa81291636016c051846111fa011c05c85f90d921b9c24f882d07f1044658d8277165219dc4338b1b08c2028c13b8b1d164e2b842fa87fb09b60fa426a882701721b2c088887308590f5e51485a4860b284415b8059128d06ae59487fb09c20c143b080e715c20fa457b8af11636118426a8a7f016e08e41eb88c710ba063c0d588150d5e1f2c522860d0c1209ec13a863289c31fec57083e91032256a26dc8d910ce1a0226ac399073a1d42257ce611cea0af2255cb2b0b7a29da1ebc85f0b8d07be46385f30ec20f5c40d830482ef18844f6405f8ff607ba011cdb7049a36d2010c0230042017a058c17702fa02c20c3c185030e02c200cc0190036017a254c2811175127e3fd89b3118d11fe72b82b488bf2cb43fd898288a729b406e44519232248457e44438ece0a3206bc55f0936051c06b40c591ee031221fc8fd074d10b65228228884f))) (q (q (ReplayFast.packedGroup 6 0x19429484cc81d72ca4595883b0be617dc0518461163a045429a87cb0d1e15ec0568041003a03ac05f80bd0b46124c04082a701f103ae0208b2b0f96038c47481c8815b2cac05184610a6a063c43980e311b6122428f86f7107202ae44b88e9008709b4075880880272c940b08b21165232ec6e58b1f10d2058c2dd804312b61a2c2e5880d0dce237402c88c700262c9446a86d30cce2c7c4ff8b2b10763ba40ed8a9d0a6a0bbc23089b910a63aa40558d3d0f2e1c8c36b8579025617d43da40ab9e7639ac6c680371b2a129c15984670c4a36846d484c315560dcc005836908e62c9427b847f0e7e268c5958e571cbe39d46668b1f0cfe354414b80d71d6a097438889d1132a3d0420e885908aa142c7a68f5080272c9458f8b2102c616ec021895b101a01644ff816116522cac434868b11ba20ec00086e7118e3ba40ed85cb153a395c29a82ef1cd6363401b8d95094e0acc23386251b4236a42618dcb15560dcc005836908e613dc79d8ebf01ce11844dc89a31d5211fc0558d3d0f2e1b7c36b80570256205c0858013034a0e6c09983570a421b4c07c88e7114a17dc48640ab9cd632ec01b8d951b522aac72b8e5f1cea333458f867f1e762cac5928d51052e035c1a78eb50e0e274476386d11e82107442c84550a163d347a8404396420584056896b163e21ec4448281164a2a740b185bb10d22cac29a8b29014620ec02181db101a213c02c85c50c6227fc2188a73000223543698237017e02f43428493021a16bc05588a4846f2c945948b2b1076028c4b5853505de21cc09d84f507ea015c1b8833080872cac41d896b0a6a2c7c5928a9d07961a6c2f987b30f9621cc09d8ad115ae26dc4da823700ae1af4095848903521b6437b87d100861162056cb1f164221ec44482811b1a00dc6ca8da11b52130c6e58aab164a2a740b185bb1cae397c434867f02c22ca41778e6b094e0acc233862506e6002c1b4847309ee2cac6a880e708c2028c41d825f03b6203442780590b8a18c44ff8431118e29cc0568d3d0f3e0a1c27a80bf017a012a056c001164a2ca40518ebf1cd639d472b8ccd1b963cec2618da11b1a32ec14b80d71d6a04447638341015a0db44a1868486db17fc5948b2b1076028c72b8ccd10d2372c79d84c31b42363465d887309ea0fd467182870e2616fc478836d096e3d047548ee9083a216423d84550a150dc63f38ae684bf028c7358d8d197600dc6ca84a70566119c3128da11b52130c6e58aab06e6002c1b48473164a13dc5908b1f1cae039c75f8e5f1cea3334434867f1e7605845948d510e9a16c477489b910e634f44d18ea9123a0a5c06b8eb30e0e0444763837104bd16ee52a88d916ed13d6595883b0146118443980e307ea13d22d8cb1f02c621a454e8b290d1217cc0c786e70bee04ec11b805702561b643cb879514c623e441943f5965614d456888a50bee263c04082a707e9097e1b687151e82107412f444d940a016453789fe87b31c441fc89d1089a199c39f899507b1113675f80e70e0e268c36883e39e8211321ecc9a307c50d3e6668b1b197620bc1ec8ec71d660d3c25745a5965614d407680f313d60fd21a7c34f08b5168607680f3060904ce09987f08b1f39ac59284af145e28a422d453781e6116a158cf4304bd058658d8537164a2c7c1588b29164e05841eb8051017e250200acb29165a00540c842b182c2247c5944161963605845928b1f0a6e2c841eb88f911f610c45918b27153a2ca417980a7163a22b44ad8941017e118405181a7164611242fa86f5024e048411082c7053a0ac417e4195997606544a4439f9aa232ec37184c31b4236341cf8b1e87ab23042c7439f89060f52176c68510e505865908b2702c22c8c17682a5163d0bb658d8b29070a112447982ed173226e405180bf0d0a168c1318943163a21a4397413d9cd6395c01b8d951b522aac72f8e75164a354458f8a2f027a28a419240239aa232ec6d08dcb1b1a2c7c33f802284bf3d343ab8f511ed20e7c191825f00c113ce7358e571cbe39d42618da1164a3634257813d0cae095224ac8070df1120e2618da11b1a32ec12a8b03032b20dc2798195030a18ba0b0cb271646058458d42a3963a2a7424a816311f623e402c843109061d8c4ad87ad0545163e12a84388aeb39ac73a8b2502790f566a883d5111e0a5a1eace6b164a354458f843907aa0a5a226c41d084f109c226457387461094449825a8acf29bc52f45619e9a1d5a29bc561165a14dc0ed8b270712107c5954561964e2c8c2ac853716422c9458f8b1d0a962cac5938b2305562ca422485d10a6a0bbc24482b10f61156659585d10f51153e33c82de8a972034407801f0c86171415b40af85e202ba29bc537031e2c9c59585d116462c8434488690f522c722a0c73f068114de5958b270a6e2cb41c48a3e8a6f2c9c5918b25163e14dc2a08b250a6e2c8458f8b27163621a434481630dce25040b24541963a1ee425287bb05e626e458d4415963e2a7444085d50dca23643218a5f0d8a1df420a453796462c9c58d8b2905de26e220bc4610c890e465938391082d138e2718b2689ab0ffc26a4037894e00da23bceab164e11cc23b4527965a2be429342038406232223bc47f08fa11da293c96b0d2110b67a883231ed210b2285c41b0ae911de75f83ff08ed0b867a68b2b1e76) (ReplayFast.packedGroup 6 0x2ca441d8b1f153a0034009895b0dea04ac4628b1d007e045414084610146056c0018689031e038c591812111b6122401583530ba600741148023097100967b787bb0c3e0bcc47c8b23004a1a24020886f02e205a4297807700522a440a8847502a60c24031828d10660174463822f0d5a037c3e582210b1a23a4246850e804b3ba472b845707f227445918f3b1656063c3358ea90b6e0a543688f43083a18b422a8121083612f42a0402384d6010a009c5f70bd617ca006cb1f054a2c6c5908b1f164a2a740b08b2900262b6c5028b230c82009c58f8b21164a004c5918161165228143208adb153a0a0400681db101e2034427864300b20a8c29e8a6314ca29ac2fa8a4b04c600cc099896b04d219942188679138627ec303802d004a0cb2006cb1f16420a04592801302c22ca45028adb153a0fa42fb82a3010e2c8458f8b2500262c8c54e8161054622b456d8a0507d217dc1408b290c82098c011870d001a2c8c26984ea801b126c0ec826308c2046405184d30dfe253c02081fd001a020415d812c810f2bf447d802b010e2b6c50283e90e6e2994535887b0826277c3328009153a2bf447d88f90bee2c8c59486410dea26ec09580fb00822614321883302ce0fc4511843b1322060404881c4810f076440f84610232028c16380d6804f256c0ed880f101a190c2268059163a17d4525802712d609a421888dd0cf2045c4e189fb0dc2071c3828383005a10ea013c95b101e2c7c502880d0c86113458e85f516522c8c54e88ad03b6009c4b888c711ba04ec043402781462ca4230895b101e2c7c502880d0c86113458e82630bea2c8c54e88ad00b2076c320813d01462ca42308adb0bea063c46e89b9004d04f6370826f010e10c439886830146118456d8026827709bc34540878146118458e826314962c7c116867900960b6436f823b017a069404381fb0b01009e45c8731095a0b2c013823507d504ce0ed8a4b05022b6c23080a3021627f41c2839705b204cc11686030862141c111410b814611842fc80d681f7063c46e89b902ce10ea06bc1330cdd00ae1f485f70d1e28d4011c2810d361a3c4fe846101461bd42fc80b902421a14439893913ed004e591801316422c7c5928a9d004600ac5078a1111b2256c2a5880f0862016433c8a5b0dbe0c441038781059e14bc10e868a8057008c0098b21163e2c943dd88f911f610c44ad4023965611540098f6f1e76129c6c682b3006e119c0058d950c4a0da42398da11b52130c5908b1f164a2a740b08e6b1aa23334011854b101e203458e8d3f00b2190c6e581150a8e1b8c2418491157e2aac31f8e61095e0dcc27b8ea903063acc72b839f1dd20f62011cb211656008c5078a1111b204ec08a8547008203ec5908b2b022a2c7c5928b29078a0072011cb1f05022cac0098f6f164a2a74594870b0046042c0ec818d0bd2122c01981330609008e58f8b2516562a743858b2905022c7401181d90bd2122c019830509d6063c4394023964a363465d80371b2a129c15984670c4a39ac58f80131cae2b4c2618da11b52354469e86e3163a19fc4a488eb1cbe39d406b84f900160da423984f70f7623e47748b2b02c211547b78f3b00460f1475a892f0a763d34235401d8a8e0a0423080a30bea188437a801d0102048409385a304521a1401c81bf005605aa09dcb2111b213ac58e41338146250c176410b9656363465d8e57199a3cec6d084c31b9604f45928d8d006e365425382b308ce18947358ad31b4236a42618dcb155613e4005836908e613dc59081610be617dc7748b1f16521904666828108aa118405186210dea16c40938d3f0d0a0e7c3358eb51d520f62055cea91e9a3acc23540139646004a012c2ad0959004e58f8b25004a256c54e8d8d006e36546d08da90986372c55584a70566119c31281611652004c58e85591d5211fc0ed8d511a7e1b8c59581150a6a39ac1b9800b06d211cc27b8f3b1076115424483530bea292c2d28ee90156226400c8255095e3acc08586670e7e09744d189d11cae10e438889951e82107442c850b1e9a3d42085ccbb006e36546d48aab095e3acc730801911322cac22a8f3b1d7e0f9c4d1811113a23b1c72b8f3b1656354421c87070da23d0420e88590a161c6414a8ccc804f11841658357028219ec01340ab8bea292c595862104c61224051853506ce08a411d838b02961032012c01316422cac58e811516520a0401288d901f100960b08b21004a2c7c0098b1d165604540558b2881f32c741318b2b0a6a028c310868510e603ac0eb85a303621f2444f40ad89da20241358216815725ac1408b2b0156076c056862104c61a12056c0a310e603aa055cb2b0146118414087b30f961bd42bd88db0912098c09088390d0a21cc07180ab1199009658f8b2105022cac0098b1d022a14d45948461014602b425288d90bea188413183530dea1a1409088730276038c11480eb0c0601942d186c90cf6009426240ad80262c7459480a308c202b405f80bd009502b659281611642004c05681db1652028c140887301d72cac29a848906ce0ec2056cb29165620ec0518461163e0a0458e81150a6a17cc2fb86f501d627f407c80a308c202e458e8b2b0a6a0bbc0c780ad035a21cc07185290cde01940f684cc81f3010400e866f03ae075407c80bf139903e605c80e30c8e)) (q (ReplayFast.packedGroup 6 0x354458f8b1d1a7e1b8c075400d965200340ec8b2b0b7a0f22011c73f132a268c1f1400d96422c7c06f8d8d006e365425382b308ce1894005836907da00340008d51026634f4371867f1b960954730857101022c8c72b813b1646395c336863b145e02ec5918667165611544348f6f1e762ca477482e50156076c00f80230dc102ae2758267015504ee336863b164e3aac51782b51d662cac22a8f6f1e763ba47a684d4826704ec0008d8d006e365425382b308ce1894005836907da037c006813282772c9c0428b2282672c8c72b80851d5211f415a8b23010a3aa459482e5165611544348b1f1ede2c6c232813303b6007c01186e08267199c39f8ee910d23cec275895b038623647a6828108d61114759882f0f560f842d840df96522cac06f839905a1037e0008133001a3ba433380de82672c9c2a88b228217028c17e4023965218842fa828116362cec01140fb83b6168c4ad8281146601d206fcf4d0002372c59584551aa234fc3718b1d1b1a00dc6ca84a70566119c312800b06d20fb47b78f3b163e2c8c72b866d010a397c754847d056a11ac7598a2f0c763334241409b965a122c0ec85a8810b2cac2e887a8801b2cac594800d165a16f41cc81ae810311a4029866d114100366668b1b1dd2003475f8f6f1e762cac0008d8d197600dc6ca84a70566119c58f8dcb054a04740808da10a2e130c6d48aab013601ec5938ea908fa11fc04083e71606268c061808501e6247441789d105c1026e594839905a1020679d8ebf1cda0dcc730853301760f9c08883411dd227447b782e0801b2cac594800d165a16f41cc81ae801b00040068b2700f62c6a031c807082900365948001059217d458d881f163e00045958f4d08aa129c6c682b3006e119c6e58101023a36541528da11b52130c55583ed16423ba44b38ebf1ede3cec6a8807b01463aa423e8e571cbe0ad4073851d001a1114517882f0c76212420480dd04aa1b8c69e8d3f10d2152c275840111b20a042d8402380461a1403a400196422c8c0008b1b165a018c2b280de80c7026c040806302c22c9458f826901f30f5c47d834281d72524449819481bf2ca459680d782de128c25088ca8137000459680d70aca076404d40d7963e2c9403183d705e62ca40008b2d01ae040c25184a101f22c6a06bce6b1b1a32ec01b8d95094e0acc23386251b4236a42618001165a2c9404081611652035c6e58aab06e6002c1b4847309ee2c7c03183d711f6079479c8ee904d22a747b785e903b2199c6a88ea908fe1cfc4d180df0dc634fc43486e90d3a285c2528b1b199a0ed446e890f01460c944e0868b160a258c6718ce10c5e222443d812b049a1d3c3e880ea81f305cc59440eb8ed60ae206fcf4d1cae39ac5928d8d09e63acc12e89d1160e15841ce832307261c6c7b383c71eba3d7c42583170e2214141ea40d780022cb40ec809b96362ca45968399076e0ecc25187fe810f184459440818102000448f8b288103018c0008b2d02c239ac5928d8d006e365458f8a9d16520e64040860d0c12076457e8dcb05e623e447d8e570686368426185eb1b522aac72f8e75010e0a040858b1a810f021c58f8a9d1d023a0c00c802103be1144300823b16aa2c6a043ca2f010e3aa4224848111a2129434586e90c3e09bc58e858901360ee430283ce81370c1c58d4087964a2c7c54e8e571cd6129c6c682b3006e119c0808ad31b2a36846d484c3155613e408e847309ee039c7748b2d16520e6420f8f391346397c73a8f6f1e9a01dc59685eb1d7e000c0588671145e3acc24f831d0136092445e823a810300045968b29073205bc25184a10ffe2c6a03bcebf02223acc4e88ec7093e2c1c42585610a760e744ca83231e821442031cb2900022cac596839903b2107a02ec2811636118405186850d51010e261833280832704115403f999a1ae42b98ce319c203b43a38484805b3ad4235402b9dd20f62014c0371b2a36a46e58aaa804f2c7469e867f0c69008e31087f0803b2cac24481151072072401188e8801b3afc08883e70889000600082a5163d000658d8b25164200340ad8001141e10c44ad8b25164200340ad8001141e10c446c82b7045e28145958b1f153a2c7c3388b290bea1bd40958127118a1b6458e87e10082045401f816902e200a45918621044100065928b21001a056c00181611652000456d801d03b6203c406843100b2231c13488b90e620b2c0128b1a803b2c6c4ad8b25163e2c84000800d02c22b6c1f485f71652056c3388003153a046405184610dea04ac36c81bd13ca0072012c5f5014611845258887154a0b74256401d85022b6c1f485f70cde0764015400196362cac5928b21001a056c58f8671153a2ca40518461003a203c40684310c8601640008a630a9a00940ed8003050203ac59140258ab61b7c0bf87f3163a1f8416583570cf62c8c149816d007224d200ecb2502c22c84594846101462cac65d84a71b1a0acc01b846700163654312836908e636846d484c3001a056c58f883f010a19c4058800302fa2a747358d510026372c4ad8aab05021bd41b984f7199a04ac19288c50db2095458e8d3f03761f843ef81b71cc2045401f82430aea3ad427c8025164a05845908b29163e2a740068b2b0026256c37a812b118a2c7408a8281003a2f4c07c8b22803b2cac59281611642) (ReplayFast.packedGroup 6 0x1bda02fc869100e037c5958b29005a23643ee814104f60f2c57c8b1b04ee1184310897d0222134c02f859f01220ab430b82751012026407489f6812311844f888bb15f21b1c1a580910dde069435f82210c3a013410980a501d619820a0c23104fa0b02089c013163602dc0778b21163a2cac594896b10d22c6c40380df0796033a077cb2b00fa2c8c5948b270ba20aac09d8141091e2ebc07788b70962284c089864a82832c74590801316462cac5948b1b04ee2c9c2e8886903522c9c15585d1163602dc19a864b100e0f741e58a1a826f2c9c2248b2b0556174458d85350912050417781530ce6043413b838d075a1a140a7804d026d008669e8b1d199a104401041658b1e3aca0a8c199095d04ee59382ab02750506595848911d904f65958547022a16f40f085df060900761148099023626944fe87cb0039010e65d8042826f06fc2148a9e82372c6c04c8951134901a658d8461148a01a41638684822315ac13f40ab802606cc6668b2b1b1a32ec22d80ed0156046a021c04301da0442067c70d019d04ce58d8685023717d42d180fa819f16f406787cd079104466c68d3d03d2365458e86b90236044202dc55f0c1e17bc02d411b830a04da088cd8d197634f40f48d95163a010c19586b8820f203436440fb963609dc051801106fe198a071c5f50f69037e590802d11b222d2055c1430525022e3428143052501f60098b2b01162c9203ac6ab1649010e6c68d3d04b6010a035cb2905ca23f403e406384d622a2021c4c31555008651783370042061c08d8198805b21a443a402b807616443c740239b1a1ef4021401380262cb40ec8b2b091616f42f385ab1651004e0008b230cda395c65d84a71b1a04fc159803708ce17b46ca800d1aa22c7c79d8b2b163633340358f6f005a3afc2368b2905ca004c58e8d3f04a6372c1528101007e120c77485391cbe18ec2b88053145e179408889d108aa1884031807b157217d407d8ea90842292c75987491d8e158c011401381560004035802d00562ca458d846d163e2c840b188690a961a5c364874d01460a044e588d900ea0d14009864311c208c453d40ab800201ac0158b2916460b9458f8b1b08da2c9c0558085163902ae593838508922c84434854b0fda1b22015cb1b000211b40358f6f199a2c8c3368e571976129c6c6813f056600dc23385ed1b2a00346a88b1f1e762cac736873901562c7469f82531652372c1528101007e120c56987ab081e11a42f28eb501be115404280631d5200aa06fc0ab163a2c8c0428b26815b3d3422940ab9cae129c6c6813f056600dc23385ed00022c8c3368e6d0e722c6c016846d1d7e01ac7b78d95001a2c7c79d8b2b164221a459482e51b960a940808da115a6130c6d484691556397c3d585e5022211541ad862100f617d405580fb1d52292c7748eb30ac60502016c06b1ede333458d8001164619b472b8cbb094e363409f82b3006e119c2f68d95001a354458f8f3b165611545948465005a2c7469f808504a62c9c75486671dd2372c1528101090600fc29c8e610c760ad423e8a2f1d66018c7a6846a80c72c8c5958547022a0b942cc859f0b16183430484b909da13bc056815102ae1d24099402d80022c6c0358b21005a2ca42328b2305ca2c7c25d800d165621a4031854b0e9a25740b184eb0d2e1b9c46c828110f6059430f87cb0fba190c493891b14e629a411880df164e19940718b2b0a9613ac46c87dd16362ca423282e510d21d344ae81d30f961a5c14085990b3e12ac0198a4e81c7059c4ef86bf0e9e028c07140df96460b9458d8b2b0556143415081a714260c6c0838579027900b60358b1f1642003459584551ede333458d8001164619b472b8cbb094e363409f82b3006e119c2f68d951aa23cec7368739005a2c7469f81150a8e02141298b271d5211f459482e508ca0d6c6e582a50202120c01f840f0a660ad475a80df1dd20f6206fc5990b3e162c05589db060900b60008b2300d62c7c590800d1ede2c6c43480df16520b94232835b054a02ac0008b230cda395c2538d8d027e0acc01b84670bda39b439c8dcb02022b4c2348667163e19fc6ca8d511dd23d34016416b803e263c35d40ab8b2616642cf858b149600cc0558a11141e2afc3304033931e00cc00f872482cf25ac347869915ae2b444e7402d9b4236a42618b2b08aa2c8c79d8aab0f561794235802d1d661b8c75480851a79037e6e5800d16462c6c0358b21163e21a40008b2905ca11941ad8b27089219fc1528167199a35440428d3d04a62cac72b84551ede3cec7748f4d01bd059e5958b270ba2164c2cc859f0b3a0c9c52587ed01562afc36441419d8e0502016cd8d0d721eac2f28255081e00b20b0c2c90b861da451b41538bf62c8a09fc2b3001501ae000806b1655012e33d8b49009503fe5918b2b0ba20aac5098911027e03fa0a8c44713ae293431e414186ea008a06fcd8d094e0acc01b84671b2a1ef40218e6d15a63aac00583690a2e11f459380010d721eac06f87d2827b2724114413b88920e42006c00d165601ac000409b93fa25ac55c400d9656026c58f82a5001904ce0d48b2b057a233427788090db61764454848681d723544de40df83ce0c4c010801902f22aaa055c6f7116610da006cd8d1b42130c01b8d951b5200346e58aaa804f35440138b1e8103)))) (q (q (ReplayFast.packedGroup 6 0x6c58f8b21008a010c5968b1b016e201c50285f3104e256a00dcb2916462cb45908b1f008a010c58d8b27070a118455b844907a202dc0a48133163a1e2c00d8f390276188408a81770eee254c092830103d6257a00dcb27094e2c7c6a984c90a122c840228d8d08ce2c8c596804316360e142308ab708920f446e581011d56365406e8149016e04cc69f86e30d72201c58e813d026a3dbc1ff8ebf023a0fb423e873d199a3d340a0801b1dd2020a0a0cb27163e2c840228b23165a010c58d838508c22adc22483d1029202dc0998b1d11fa08a42fa8277014617e42d1837e827b2c7c3c5846116460b242b6805505ca189c08f819f0502256a09acb1d163e068409a8228826700b447980a681073aac59380431d7e2c8c65d8e6b08fe11dc099884b01de197c0a88aa280e317d428c86f3010627f4032807080232c6c00884610146273209bc25d127a04b2099cebf07fe20ba089c5230eae044c096c39d0e3612d208dcb2503b6046455c41139ece3da422a84fc81ff2ca40b784a1025903be4e880ff072a115479c80ee82172cb4130886081df3d0420e8561075e3d342164091859217d452580a308c2182c3078b99070a0bf449f804907ee0fec260836f043e2cdc13983b08117028c2fa868c80fb1c44048808b00fa27441ca80ef08aa3ce4085410d871a0be2085c07d0116268c4e88b070eae0f1c27040ff93a20e54077c523084d03ae6668b1b113214da073c1e70895027e2f3809f127d037e154876514ae236436440cf997600dc0e089a919c633840768747090902be0d68ab4815b219c56385530d2e0d1c3728a0913661edc57540ab932a148c3ab839d06460e4c38d8f67078e115479c40a5883e0e7479c8b0709310246388894c81170ffc12e407d87fe1cfa030c2c90215017e05e80bf0f21016e58e85b9031a2cac2a3813b00b605644a988e480b72cac2a38b2702760aac24b404380262cb40ec804280a723f40f040439656004c59685bd0916179c2d58b288057077421f401d94e6187a009c013163602dc595801d0026010c5918b1b164202145938b2911fa123424786850916129440385f315f2118416c811b026500765918b2b0086151c00981b3022a2c6c72b8f3b094e363409f82b30f723aa459488fd00563afc230845506a602dc310801d1a7e07a46ca84670bda372c15281011aa614e4371847d0d72397c15a80531e9a016c02180130286291a02dc2d902ee1a1404f80ab0236269431d83371d66016c0a381a1070d016e7b78ee908e1014e59586211636118447e81150b7a16e40ee859b02220af40bb86850716027c0e889a4803b2c840098b1b005602dc4038b2b164601f402187b9164e2ca43108547022a0d4c22a8ebf1d5206cc6668e571e7632ec2538d8d027e0acc4348965005a12a42008dcb1aa6063c46c8ee910f2221422784c91b2a119c080853908fa014c58d80b7100e1184595855f00b606840a2801c80a73dbc30f8a7314d217fc39e89a31e9a1d4c0298b1b08c223f459581dd027a26240bb40538be60ebc5788323067a0184192871b0d720cfa015c013163602dc0218b230f723aa465d84a71b1a04fc72b801316422cac03e8b27165225ac6e5844f0566014c69f81e908ce040429c847d1b2a3ba42a3811506a6115433381b3199a3cec4038af9054a068c1668d53035212cc15e86e3053e1ae472f82b500be3dbc0158b2b00262c8c590804316522c6c08a880715f20b342a384b3053e23f40ee859b074e0884342808909d209dc4c4402b8a4e22d41bb8f4d15ae2364235802b12c23acc114871301da28bc22d863a80bf0ce457c88070a8e045458d814705de196c09a85311402182c13b88d914aa0adc2c886550f9e015c045882a80a7004c5918b1b1642010c05b8b1b16561ee45938b2904ee21a44b588fd022a201c57c80df07960b340c681dd0b360e9c15e82210bc226242bc404396422c6c591807d00262cac58e8869016e201c02184a5091600b445d87dd1652063c05288270be5010e59080131636017c05b88071d7e2cac22a8e57094e363409f82b31a7a07a423385ed1b96040429c8b1d10d23334591807d1e7625946a986e30086397c2b8805301ce2ca401684a911763ba40c788d910f222144d187dd01223dbc30f8a7314d202942ff80af1d520ad441789d1083602b458e80131636017c05b8b2b16462c8403e8b291dd200b446c80910c3e29a453988691176221443c818f0fba02942ff8ebf1976129c6c682b31a7a07a42338dcb0202333440389651aa61b8c0218e57095202bc75482b5105e27447b78461027e17b429c8e5f0ae2014c22a8f3b0b42179c4f7851302363d3406e820508b63b1c31d80211d6502be58d84611656174431f8385137225040868ab705fe262445b40a596561884593813b015e26e2048cb21163a21a40098b1b016e201c5958b23165200b446c818f117604dc06788270be5017e5958b211636004c077896b00be139405b405f80262c6c05b80ef164201f4089801316362cac5918b1d165209dc4b58869100e2be401688bb0346037c1e582cd11b221e40d487dd0c3e24c45398a6915a22ce4237827b13be017c59588d90fba2be44038b1b055611241698aff0a36118431080ff0c8a044421e827505e2167c1c5405f82821884269805f0b3e0bc445b838b1312) (q (ReplayFast.packedGroup 6 0x2c9c4b583ab055e28c415684ad044e199438186e080472b9c05c8607095a0ab4518401f965a004c00d8b2712d60214021878503b62b6c590867d140a062c5918641098636847548d8d164a119400f8eb30f5600a401b8d951b52372c555401f803e2cb40098b21010a010c00d8b2715b625ac33e8b23140a1e140ed8ee91d5239b4592866d094e363415980a1027e395c2f6873908fa3dbc0c58a4b098636843338f4d1b96040456981e70e7e097407789950e22103c3f48b03004e008a030cb1d107a21a4537865d006a08ac592835b0466119452484368067025c124823d047500a6525832e804f21a4019807080470204666401f964a1194591866d06b62cb4009801b164e25ac04280430f0a076c56d8b210cfa28140c58a4b08c6203432084c31976129c6c682b3014236844e086671d5204fc4358dcb0a8a237c11480db02020994485801f046603b414083690a2e3544014812b0a6611f423f8eb30e7e097477489d1072a009c69f886910b6263c36b82db11ba294c01140279cda3d3472b840f0e22265429182b1052a3332011c2cb12dd007e5968013010a010c5938adb12d61a4c5778af51b962c8433e84c31b4227045818ccd0002010c6c68cbb0102030c34e80ed0c5e0cf41148a390ed629f403386148037129c0428d8d027e0acc0218b2100263d345968b2300363dbc502801f0c822c6c0118b1d03e621a418180a708ce36542b78b251cda0d6c3368465011e368431284c31b520da428b8dcb1556395c77487ab06e6397c05d8469004e3aac4b587850bea076c0b5402789863684759807d081e2c0c05b802680472c6c590801f16462cb40428043140a19040098023164a0d6c232808f0136076c2fa8a4b08ca018204dcb2300462c9404280131642010c00f8b2d140a2c6c1ad869b12b62b6c2fa80d902421bd2047cb2d1102201c3f589f912b9008e590801b003e2cb40428043140a3dbc65d84a71b1a04fc15980131e9a029c1eb84bb0e6e34fc7748e5711f223ec5328a6b03d210c42338d950d3617b456d8acf1442287c50c8eab067a3ce47af80230d8a032a011cda10c4a130c6d4853908fa372c4ad8aab10f6333472f871309e20cec2b880e7090618ea00fcb23163e2c6c0a48b1b163e02dc25380851b1a0acc58f8d530992119c6ca8043165a2c8400d80a71a7e1b8c58e81b30046023c72b8737027e0da42398a051ede004c7a68807113a1a6c7748eab1442286423e8f391ebe372c666801e811f02140218b2d0036029c58e88411635006e00d80850002023c06e80b71635023e042801b00022c6c1ed81a701362c6c042801b0002010c5908013011e02da04dc49d1639023e59688070fd625dc12c882312b5006e591801b031e023a048cb1d101a15243b1873b12b5006e04d80dd00362c745908b1b01c221a434481db012103862a88b22806b01644ff401b9646006c1318b1b034e1f240d3803481bb2c8424a8b2c81b311241fe821481372c7c04d85210d0d026e2a88b22810b021458e8b2d16421fec00980e11642021458e8b2d0ff6026c46c84ea8137037459180131642026c0428b1d165210bc22482f301b22cac1558b2d0ff61a6c20383cd04160bea070cb2712d6038446c84ea81bb2cb459087fb10ce2c6c591874d137102165968b2110ce1fec00980dd01b2021459140dd964e25ac07088d90d910366590845f002502e64cd899f0d9d026e0098b21165a1fec04d8b1d01b22c844338b2d0ff60f2c58d80b916450366593896b01c2236427540b9882e2ca204dc01316422cb443387fb0136004c590845f010a2c8a04dcb2712d6038446c86c880f72c9c35b82d5052207fa038c2e514de187c524835b00e9019619486c280972c74438869e80633d747af831d0a02094447b88a9099613441454025858a1a8a00fce6b1d562c8c65d8425056a397c2718e7502c9006e14e810c80272ca400d8b2d003e004c59080dd165a2c6c05184610ff617d4570886d039e256c0c7868f050227f443989f70172019411481210de9007e5948b1b08c22cb40188a0501ba2b6c00d8b23164217d4320804b164a0d6c16482a50236028c55c809b11c20e6c08c801f004a0ab445c8585045a234c0928281024e1a2c071886901b21aea025cb2d15b628142fa87bb11f623e42188585023225cc152895b016e1bd455c812b0cd2000201ec8f911f622044ba803d000100c606e801b165a04d458d804b1656004c2448b2d1652118459083550dce1b940c787fb054a256c14080a313ee00c4038404b81ba2c6c03d801b165a2c84152804b0bea04cc5908b2d0ff6042c4ad884714f104d606e8b2d16462c6c09a8013165211841778b2110ce2cb43fd81cf038627f40704135963601ec06e801b16422cb459182a5140a012c594846105de04cc5908b2d16660d544fe81ac826702dc000404b81462cb42fa8b2305921574173809b0f0a076c525813300962ca2099c80d08da2b6c5918b1d107a21a432e853f095a22fc45c822b0862237411985c51455012e55c839b08da028c02541258592117449a407b80362cb45918b1b164201ec5948449070a0bbc468835500020a9405b40dd81ba2c6c00d8b2d024a000415280b6824b03745928b1b164e006c5968b2316420d540c78b2913720bcc17781ee81bb2c9c03d8b1a81072cac2a3852a8037) (ReplayFast.packedGroup 6 0x2c0098b230036128425188ca8037002c0ba8b28801f003c0028001164a2c7c3fb87f900b20f5a007cb27000a2c94134800115da002c5948b1f153a1adc43380130bd22c8c24d853d00361dbc00783bb04c6242c0068139025616ac0a58039081a1b64104820d01a9006e005801309362c8c29e8005164a2ca417780010bd2006c593849b083209a45768b29163e2a7435b85e90ff61fdc3fc838109b2237402c8ac3045a056c33c80a90a5a0fbc032837b024e04144558981077e072c34a401b80362c9c59282690019006e1e185ab158614f41318209041a227c09c400f8fee1bac26c400d940a0d1c0fc895a8017001458f80010026003c0ec800500262c945938b29163e00045d385e91646002c595848b0a8e28fc5958b25164e2ca430886b70b1625ac43687fb039e256c0f781150dce1b9448988f909661d74156880b13d2003457086c2801f004c5928b27165218445d38a9d0d6e2c740078b1d04d2012c53780ac801f003c4b587fb039e2b844ad8163069a297c321801d125e244c5348413001a0a3a007ca3f1655003659283bf0cca266c4cf895480172ca4308886704d20f5c47d84d9015a1a5c31c8bf703f1001659480b70016004c002800d16460b940124005802617a40ec8a4b000a2c7c005846516460b94593800f003e2c74434865d14de20f42328b2305ca2c9c56d8a0502c602444e08a49006a08ac1ad8233086d002e0028b1f08ca2c8c1728013174e009c0098611163e001458e8869164e29bc350883d077e002c35b804b015a25a400d400b800a2c7443480130c2229bc58f86a1164e1a747748ea9197634f40f4867f094e14244648d510dc6101400583691b4226a46d48dcb07460fb423e8ccd1ede18245d3860d0cce17a45918d8d03b2130c52582550046197c73081e500c20c540c18f3904d2285c010873f1346237475980290d16222403340279656010c0f28b270d6e2c744348b2312d60d543fd81cf15c20fa40c787ed069a2bd4577843313ea149403d401b91721a9a007cb290832017c1d4400580262c8c00d800503560314007806a800b2ca400980050036003459182e5004b11941cc83a5015e02f405f87910f7d0016009801b000a2c8c172801f82de128c07f4005802617a40ec8a4b08ca2c8c17288410036001454e80270936157444a82631586169c22087c105760b14185835900ae01240124005802617a40ec8a4b1646006c00f8023164e2b6c4b582e5164e0e640518727074a12b405e80bf055a1e440028160804b00cc114401f86b617a40ec8a4b0b720b9424d855d112a236c03a8ac304a2024c37f831f0b6a009200dc0131646006c06288fd1651006e594801f00360794595401b9082004c30885e9164e01c400d83d704d223ec2a980ad158e23745fb895b0502076411f401b964e01c457686b70026210400f861108ca2c8c17280311a7e29bc00d86e7031e00bc056401b802618445938867174e1cbc0098867169a29bc3b78aed0d6e119459182e50bd2079452580db09fe006c2b484a5041e066c15d8433024e1a12018cb270cce3aa401b84a70026372c0918d51040604040388e570a7211f4591866d1cda2b4c0f3873f10823ba457686b710ce007c666846505ca2e9c2f48da10dc6033c6d483f30f563acc12e89d1072a028c39380310dce1b943f685c913ea0ed43fb89b3108e093a018c013174e2c8c1ad86111ede1824172860d0bd23d345a6872f00621d4c05240718026210400f8ccd0c2232ec01b84a71b96048c6a8820302023dbc3048465174e183459386670bd236847548b231b1a07640f284c3149636547748f391b522aac1f6847d00e234fc434867f0d3a01841eb8a9d04d2193450b892d1cae129446e8033056a397c06380290d161cfc44489a300ce3acc10d8255064a338c67080f306f203dc07a82290a86155415f807f050501c62618841002607646c68f6f1b423d3465d86e3090639840c1873f1346395c10d8eb304ba27440558b070e221d5c05182c9014a06247ae84fb062e04c41bc8b3e80cf3d3412e89d1160e1d5c05180a512c6091407240618cfe079479c80130bd218440ec8a4b1ede372c304846516460b945d3860d1d523d3465d847f0e7e268c03086e70dca1fb42e4844700e203b41288325128a09543a985331d6604da030cb2306b621a40f28f39002617a430881d91ede1824172860d1d523d3439780310ea604b40da402990f6218c345401f80262c9c591858b12d616640148b291082004c38680270b3217a42cf834900462c9c009859f0b322b6c4b5859d003d00a65958043022a151c43387fb15c212cc1e5888316520b942328432804f28145938adb12d61eec25d82690c3e249c48d88fb14d62994218899912b62bbc43d86651186277c35f857712521bbc37d8106804728140138b22803f2c8c1ad82e5002617a459380a30e4e12b4156806d0d76024c0b0401b964621a44c7807080272ca458d8b2d010a010c00d8b2715b6004c590896b0cfa007c05b8b1e803f2c6c59680850086006c5938adb00262c844b5867d13822c8c50287850c82062c0ed880d101e292c0308b2d0026006c593896b010a010c3c281db15b62c8433e8a050316292c407880d16461904231801f0c862a74134805911ba161454285db0cf202a45358a650066008c591853d0c82))) (q (q (ReplayFast.packedGroup 6 0x9200cc12b05e9004659282e5059215bc49985c30516018c003cb2505ca0e641ad82c90292179c16b85030e660a2c0958075016a22a436e809901d2024c0e6893f000e01bc06682190ffa042418582e8801f000c59280130592179c40f8b2880132c74434861b0d4210ea001cb21000a2c9c004800f00122ca40098005100e000c59180a70c22134c275400f80860034013400980060014594891f08c2004c1cc85e710d22c8c01686e70dca063c26986090c1a03245958043091616f412387ef025e07c415e8b1f009a139c0df80c080072c845948ee91646004c002800f0036007458e88fd001227bc01481dd000608bc00840039d52129c69f81e90a12003c6c684671b96040408e8d95163a004c5938005003600740d980430032247c00f8d530dc60d841f6847d164623f41238f3900123afc7a6847f07ce268c00188f91976129c0f4850908ce372c080847f1cd6007c6a98f6f16462fbc47d8e5712fe2c6472f895b14d62994666834f1cea21e444289d10b1e17fc12b81128007004c00d80030b2e0082001c013164e0014007801b003a010c4f9801916462c7447e82471e72002475f8ea91976129c69f81e90a1236342338dcb020204746ca81b3123e007c6a986e306c20fb423e847f07ce268c73583731ede11844f785e71e9a00842cd8831058e1ccc426800301d639842578076805311842f383a10ada05ec164809505ca1e443998626804b2744052402180322c8c0098b27000a003c00d801d163a23f41238f3900123afc75484a71a7e07a42848d8d08ce372c080811d1b2a06cc021891f003e354c371836107da11f423f83e713463dbc08885b913de3d3457e8a991526008400981dd0bce063c03480fa804321d4431886f0bfe20bc4e88b070eae029427d80e502ae2934045401f87ae23e407c401d80862c7c4578805010e007200dc01900262c8c00d801f1651006e59180130032003c000801b1651007e58e81dd02de1284465401b85ca007a00cc00f000a2c9c0218adb100e28141f488270eb500260078043163a00145938013164609a40128b29073211842dc86110c1a2c8419c8009003a3ba407c81dd036623f46a982471e7200642cb84a10b0e0e2c72b801b0ada01540bd82c905ca0d643c58627016a047c087863d03c61a9200dccbb1a7e07a46c68d951b961b8c1b08e5f1ede3aa45918e6b004239d4759858f1999006658e8013000a003c0218025164e2ca43088b21067200740ee826901f200243068b230b7211841cc85e7003610d40c786850532164416380190ada01542eb83590c4e0d7c1ae80b5013224fc20580730806289c3944019802607647358b27002600945948b1d1646001400780430c222c8419c801d11fa0774134800901f2006c05e84bf0bce1a14418818f0b2234fc0f48d8d1b2a06cc6e58d530dc60d84123860d0b723aa42d580c70ba600640148eb3145e39d472f8e5680532c9c0098025165200140078043164200245918b1d0c220ce400e88fd048e3ce477481b304d203e46a98f6f0c1a16e41cc80211cad00661568b1d1d020df400c80b1061e0c34513888d0d2a05a2010cb270cce3aa42538d3f03d214246c684671b96040408e8d950dc60d841f6847d08fe1cfc4d180431e9a097401089d1003202c458387090eae029200dcb1d164623f400981dd0c223dbc30684610732006c2b6805502f60b2417285d70ffa0d64313830b05861e8c1c5401b802607647358d3f03d236346ca8b1d0366372c6a986e306c22c8c47e82471e72004c0ee8ee90b720e642f38ea90b5600a400d8012805312fc45b82f70616395c7408e5f1cea23bc010cb270cce3aa42538d3f03d214246c684671b96040408e8d950dc60d841f6847d08fe1cfc4d18e6b00863d3412e89d101562c1c38887570872008405240259642003c0218005164e004c59180090049003e002802900262c9c35b800516462ca41cc8b21001a04bc3f78867001d00a65908027808a04bc58f402581ae2ca2010cdcb1a7e32ec7ae8f5f09f614041bc81991999007658f803d07ad006e2f4857d013a080434640098012281456d8930801f003c1348aed102618e2007cb1d163e23f40ee8b2b00a6063424585bd022a16ac3428221057a022426384cf0af2011c273819c801b2c8419c88670fde1fd40ae815f0cc1001659080050026003c0028013003600140098b27003a2ca44f781d9008a2c7c43385e9103e184416582c7001a1a5c345824f0ff61fe4373822500b2079432181f50e8a2caa00ecb291646004c26981d90bd2207c1cc82c710da0f0425187fe803702dc00089ef1571003e5928ab907322ca2006cb3b00b9001605b80048017092c09485e9163a23f42dc81dd00561e4411088b7057615143c5803b008e1d94005860d03be01e4078889b0aae150c26f80b30659002e58e81dd03b217a409c85b303fa07dc456878c800b004c0ec800b000a2c945938b29163e00040068b1d001e1fec3fb87f900b2153c56382690b5a2caa007c00d163a00145928b2716522c7c00086b710ce004c2f4800f03ca2cac41e865d15da09a4025876f0776242c0958a7911ba08941da81b90081003e002800b0002004c59184d310d9003600280011652002c006800f00262c8c269886c801f16b4595400d964e001459282690002004c2f4800f001a) (ReplayFast.packedGroup 5 0x22c12282491652069c004800a800f000c59180151652000c0098b23002e2c940078007025e2c84433838f0892119417287ed03b21cbc59282e30bd213742f884a30b060d2404b83e4802f2ca400980030712005c00986111646000c2248389000e2a740078afd05e623e447d88d10aa5005e59581d912f1001e5918b1f02922ca458f801300060e245908007001e219c591844900222cac4bc895911a20a22008c6111642285c3268a070c721fe4563805907a60b7a003cb29163e2c740098003000e2c8a007cb290026000c591800f164a0b8c0ec838f08920b942f884a306c9003e009800f03b2000c2e0804316462a741c482790c6e129425084a30922159c1798b29163a112402885f111fa0002007cb29001e2c7458f80430026000c591838f0c2218243068449164221a40088b250ada015423282e50fda0d44016836b0d1602d4376401194de187c2528102801f2ca458f80031646001c0094009964200b41de864c800f23f4003859704821e42003c365000b005c2cd40038026001c59180030942128c46540038006001c5918149163e0014152816f1651001e0098b290c223dbc0078b21000a000c5918149163e004c4578803025e010c1528dcb03b22c942368b2706b60e641728007094a128425185870d0a10cc7748009005a29bc07e8479032e013c3c881a504e2027a004c0031646052400985e7164a3aa45938b1d0012026449f898716c61762004cd51197634fc3718b1d083e3ce43338e6d16462c943368037094e14246c6811d0e7211f423381011cae2b4c0f3873f1346365458f8f4d063a1d4c05289d104ba3acc3d5803e800f2c8c0018b2505ca004c3068609001e2c840028149163e22bc4028803025e010c44082a503b211b42f38b27018e16ac2e98007005a29bc373818f0b920ed421989dd00220022003c00500062c945918149163e004c0978043001e0b9415285e703b216ac2e98ee9018e0e6420f8f390c1a18241ad8f6f164e199c7548e6d0cda00dc25385091b96363408e873908fa119c0808d95164222046a88f4d163a34fc371801900062c8c0a48b1d000a2c7c009812f001e0a942f381d90b56174c063860d0c122c9c59088af100622044b48997076a26bc4d588dd045a1a2c2c8801b01a6001c2b7875e80372c8c0018b2505ca0d6c0a48b1f000a04bc0218b210592004c2f38b2715fa15bc54d8a9512661454399828b022e01d41b187050dfa1c0c32882330d7e184c44686b1117e108c14240199382004472b8ad303ce1cfc4d1801900da0ab425689c5138e0a6c49f86b901321eac18e801a80332c9416b80190a05006e759875304ba)) (q (ReplayFast.packedGroup 4 0x459280070026000c591800910da063c18c40099652004c00385930b320004592859f0e1a0024152834900862c842c580031646182430682e500462c740aa87d9029a173a004c001163e052459140018012000400380130b3a000c5918b210ff6219c594844908ca0b943f686c88013010c000800700261c342cf85930b32162c0018b23014e2c74594844905ca00245918001000e004c3868043014e2c74594800305c6167c2ce88fd03ba088404689b080132c7c54e82a5115a0d24505831b02aa08a2000c013000e000c00080150002004c0038b291642219c3fd8b230006112430686090b3e164c2cc858b163e09dc094800b16560aac0078b1f001600040098007002e2ca4001800d0011003e47b8011163a08e43a688d90fba2bfc1ef800f0b29004658f800b1656000400980070e1a2ca459088670ff62c8c00184490b32162c04184e901be00ec17987888017004c00080070b3e005c594812904ee2c8c2c9801100162b745028b210ff6135c4bb875b0c72208c221400b832623dc2bf82450015005e00080070026000c00a8001163e011459040158e1a16745918b290892118443681ef05e61fb2007c42b09b5002659184490b3a2cac0688b210c1a166402d820b005a084419040018002010c00380130e1a167c0018b23016e) (ReplayFast.packedGroup 1 0x16362c8c59480130002000c0c882f105d60e3c46584a30bce170400285b28003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040010000000040060000000000000800080000004a0000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040010000000040060000000000000800080000004a0000010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040010000000040060000000000000800080000004a0000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 55, 58, 87, 103, 157, 158, 170, 204, 218, 230, 235, 250] 0x4000840040010000000040060000000000000800080000004a0000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j6.mp hpred)
