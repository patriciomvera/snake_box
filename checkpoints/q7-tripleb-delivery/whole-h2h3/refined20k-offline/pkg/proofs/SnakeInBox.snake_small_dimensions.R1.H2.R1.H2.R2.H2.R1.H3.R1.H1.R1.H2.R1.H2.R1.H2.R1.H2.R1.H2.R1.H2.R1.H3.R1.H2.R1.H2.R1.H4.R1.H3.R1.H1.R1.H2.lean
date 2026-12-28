import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021fc3783f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xf05d9256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb8569236)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x122e3e272)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2744a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x109e0c416)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x124898)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13de74282)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744680d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xfedf625e)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc8589310)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13e8cc)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c578a7)) (leaf 0x11419b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x114621440)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe2dbe37a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c69128a)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(bitC h 12 1 3 (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x20238460881)) (.fork (leaf 0x13623445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf85e925a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc157b2f4)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12a64d276)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xee1cc33863)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x134838)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdd5b3364)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x145683286)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a224446889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x103e00260)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x122894)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x137e6827e)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac738e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11ae2e26e)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1298a2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1546a128e)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x110a1f)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf45e1258)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbd5732e4)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x126645274)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2744a815) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ce12266)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdb5af24a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x12222408809)) (.fork (leaf 0x11018f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x121812)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x134e6227c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da394668c5)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11762726c)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14fe9828c)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 37 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x5702e)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfbdf025c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc4d82302)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13d84a)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2d44e895)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xe05b924c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x148689288)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a625449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x106e06262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13ae6e280)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb4561234)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xecdd2254)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1498e2)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xf25dd256)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xba56d236)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124e42274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13f6774ec)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x11620c05803)) (.fork (leaf 0x15e2444788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x102145) (leaf 0xffdf825e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xca58d240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x133e6027c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63ac5d8ab)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x115623444)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xe45c124e)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14d693524)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 40 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x87)) (.fork (leaf 0x19626c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12e8ac)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc357f23c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12c651278)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023f44087d)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110619430)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xdf5b724c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x146685286)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xea1541a815)) (.fork (leaf 0x340580a012223846010) (leaf 0x1538f6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x105603262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x140850)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb255d2b8)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x138840)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xeadce252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x156ea6290)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023e470881)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x12d82a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbf57723a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x128649276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bd))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10de14266)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdc5b1360)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x142e7e284)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16224447889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x102dfe260)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xce595242)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x136e6627e)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63ac6d8cb)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb615429813) (leaf 0x118e2a26c)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe75c738c)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1478de)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x6a054)) (.fork (leaf 0x19a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc6d8623e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13065927a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec4e89b)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11361f26a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12781e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x149e8c288)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x15a29416825)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x108e0a264)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd5da4246)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be70280)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb6565234)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1398c2)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d53a8)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x104a07) (leaf 0x15b6af292)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x20220430841) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf15db256)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xb956b236)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13a844)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10a60d418)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd85a9248)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x10316d) (leaf 0x13ee76282)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xff5f725e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x120890)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13365f27c)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1622bc568ab)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x114e22442)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe3dc024e)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14ce92522)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 18 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x85)) (.fork (leaf 0x13623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf95eb25a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11e88c)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13c8c8)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c440871)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xde14427847) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12689c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x145e84286)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a228448889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x131832)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd159b244)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13866927e)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb155b2b4)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1488e0)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023fc70881)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf55e3258)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11d80a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13b846)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae2644b893) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x10d613266)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdbdb035e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15222414809)) (.fork (leaf 0x12223c46889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1025fd260)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xcd593242)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13f8ce)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c6b8c7)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb615429843) (leaf 0x117e2826c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe6dc6250)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x150e9a28c)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 26 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x5d03a)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11f88e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12f65727a)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3545a895)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x111e1c436)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xe0dba24c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x14968b288)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1422741081d)) (.fork (leaf 0x16625c49883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10760740c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13b66f280)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb5563234)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11fe38270)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xeddd4254)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x15a6ad292)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 43 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12c8a8)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbc5712e0)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x125643484)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2d44c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1338b6)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1428d4)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14620c11803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x105145) (leaf 0x1005f93f0)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xcb58f240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13466127c)) (leaf 0x1101df)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f63cc5d8b3)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1368bc)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1288a0)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1468dc)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x4f01e)) (.fork (leaf 0x13a2444688b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfb5ef25c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc3d802fe)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12d653278)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2b44e88d)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x110e1a432)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdfdb824c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x144858)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x4207c0e81b)) (.fork (leaf 0x13625449883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105e04406)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13a66d280)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb355f2bc)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11de34270)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12a824)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x157ea8290)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023c470881)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf75e725a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xc05792f0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12964b276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf61cc2d853)) (.fork (leaf 0x13225c4a889) (leaf 0x63e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10e615266)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xdcdb2362)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x143856)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xda1341680d)) (.fork (leaf 0x14224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x104147) (leaf 0x1035ff260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcf597242)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x13766727e)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a8d3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe7dc838e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x15369f28e)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 46 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12f8ae)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc758730c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13165b27a)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3945a8a5)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x113e2043e)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe25bd24e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1458da)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10960b414)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd65a5348)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x141852)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x11b806)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x121e3c272)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12b826)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15d6b3294)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 32 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e4748b9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf0dda256)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb8d6a236)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12363f272)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2744a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd7da8248)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13e675282)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xfedf63ea)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x120810)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x132e5e27c)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee39c5b8a7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x114e2226a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe35bf24e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14ce9228a)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 32 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 22 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x5)) (.fork (leaf 0x19623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf8dea25a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x11e80c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13c848)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf61cc35863)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1348b8)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x12681c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x145683504)) (leaf 0x1f63b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xde13c1780f)) (.fork (leaf 0x16228448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xa212423809) (leaf 0x103e003fe)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd0d9a244)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x137e684ce)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb0d5a2b2)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b62f26e)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x148860)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023fc7d8df)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf4de2258)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xbdd742e6)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x126e46274)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x2b7))) (.fork (.fork (leaf 0xda17426845) (leaf 0x10ce12422)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdbdb024a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1322240c809)) (.fork (leaf 0x11318f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x101dfc260)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x121892)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x134e624c2)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3946a8c5)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11762744c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe65c5388)) (leaf 0x1722dc59897)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x15069928c)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 26 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x5b036)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfbdf03de)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11f80e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13d8ca)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3544e895)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x111e1c268)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xe05b9370)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x148e8a288)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13625c49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x107607262)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xd45a1246)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13ae6e4da)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb4d62234)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f637270)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xed5d3254)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x159eac292)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x18622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x12c828)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbbd702de)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x125643274)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722d41c835)) (.fork (leaf 0x1aa2744c895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x133836)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd9dac248)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x142854)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12620c09803)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x150870))) (.fork (.fork (leaf 0x103145) (leaf 0xffdf83ee)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xcad8e240)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x133e604be)) (leaf 0x3bc3f8700df1b43384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2ec5b8b3)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13683c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x128820)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14685c)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 3 3 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 37 5 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x4e01c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xfadee25c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc357f2fc)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12ce52278)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc4087f)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x110e1a268)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xdf5b736c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x12e25449883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x105e04262)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xd259d338)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1408d0)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb2d5e2ba)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1388c0)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xeb5cf252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1576a7290)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023e460881)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12d8aa)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xbfd782ee)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128e4a276)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba16c2a853)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2bf))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10de14426)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xdcdb224a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e4fa)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xba1340e80d)) (.fork (leaf 0x1a224447889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x101147) (leaf 0x102dfe3fa)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xced96242)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x136e664ca)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1b235c6a8d3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13783e)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe7dc8250)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x152e9e28e)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 46 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x79072)) (.fork (leaf 0x19a2b44888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12f82e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc758723e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x130e5a27a)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da394568a5)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x113e2026a)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12789e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x149e8c516)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7e0dc17827)) (.fork (leaf 0x13a2644a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10960b264)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd5da4346)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13be704de)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb6d66234)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12163b272)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xeedd63aa)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x14a864)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 6 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf1ddc256)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb9d6c236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13a8c4)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa25449815) (leaf 0x1578fe))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ae0e264)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd8daa248)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10616d) (leaf 0x13f677282)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f18d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xff5f73ec)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc9d8c240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13365f4bc)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2ec568ab)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11562326a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xe3dc037e)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14d69328a)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 11 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x7)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12e82c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc2d7e23c)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12be50278)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e440879)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x110619268)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xdedb624c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x145e84506)) (leaf 0x1f63bc758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13a2540e815)) (.fork (leaf 0x1a22c448889) (leaf 0x153876))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1318b2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd1d9c244)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1386694d0)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb1d5c2b6)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11c63126e)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea5cd252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x1566a5290)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023fc60881)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf5de4258)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11d88a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13b8c6)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10d613424)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdc5b124a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x14267d4f8)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19222424809)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1025fd3f8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xcdd94242)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x13666527e)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac668cb)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11862926c)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe6dc638a)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14785e)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x6604c)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc658523e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12fe5827a)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee35c5b897)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13583a)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xe0dba372)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x14968b514)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x7a0d416825)) (.fork (leaf 0x1a62cc49883) (leaf 0x15587a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1328b4)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd55a3246)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb5d64234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x139842)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee5d5254)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x102a03) (leaf 0x15aeae292)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 1 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf3de0258)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbcd722e2)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x125e44274)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b3))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x10c611266)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12589a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14167b284)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18620c21803)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x10c145) (leaf 0x130830)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xcbd9031e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1346614c0)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba354668c5)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xe214427811) (leaf 0x116e2626c)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xe5dc4250)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14f69728c)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x5602c)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc4581300)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12de54278)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3344e88d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdfdb836e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x1448d8)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xba16c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x154878))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x106605262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x123816)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13a66d4d8)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x11a804)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12a8a4)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x149862)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023c460881)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf7de825a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x129e4c276)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x20238440861)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10e615428)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdd5b324a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x144e82286)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16224446889) (leaf 0x152874))) (.fork (.fork (leaf 0x107147) (leaf 0x1035ff3fc)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x122814)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x1376674cc)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c728e3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x129822)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x153ea028e)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 46 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xfe5f525e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc7d8830e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13e84c)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2dc578a7)) (leaf 0x10f19b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11462126a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe2dbe24e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14be9028a)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x109e0c264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x124818)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1418d2)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb7d68236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12263d272)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x12b8a6)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x15deb4294)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 32 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20e21f0c0d101de05021eac66902810f3627f84f68793312c0bf8c4c8777188c41a40e3905a21ac07143b9919a1f921dbc30b11360c1a048c09110590ed65c38b9887672f8c0b98be4874b31ac1d243af901e0c1a1d4c5e710650e9e1ca82b486df0dbc63a43a586de31ca1d1c7950f26211a1c8c3c7110e0ef21c3c82f0c46152c082c82f0ada04142b543858a0605321c1c3d103460f0a1bec5b709ed0dee1e883c2867f1fe419f43778ada0dc62c88595108d0dbe637818118e10d7e44e830e867f147c2ee4183830620c219ec581118a160a119c66b046507d655081f515450b7e16f883886730ae444882b4865b06041f440918122126c419426f905e188c2a5882f087a1efc2b5426984de09a409f43039062146c2c0430182b613f42a384f685f71c0446a86fe85f3136441542f786820bd61ef83bc85e70f843ff883285bb1c1c16e42f185c20b8c09f42df826e1bac16ec70b02990b5626e882a85a7222c2e842d18d8a1b240a042cf9066079c43e81e2826f20e437381370dd50b3616f82dd027d0b2e15f82c502850b266468c9c83a7074c58142b783a62c02157c1d315fd0ab60e98afc831b063450b42ab831a2852150c18d14250a160c68a1085070634507419d833a2822140c19d140d09e60ce8a0484cf06745014265833a28020d8c1b113d5098e0d889e884c306c44f3425f8362279212cc1b113c5093e00589da849b075c4c4424783ae261a122c1d71309090e0eb89828483071c4b341cf839e255a11dc1cf12a907460e8894883bb07444a341b7927207740db892a846f07744934235904a142a119c82704b108c64118244845f0c6c184422d8cb61e5c3ba422b82b2121436784788453038c4164227962a19ac58b41d395ee000457c417b82f620c20e6c7cf00b620c20e4c82f0ae222b42b741bb92be2584043c491010e20e20d8c9df02b627820cec9fd13fe04ce29088310266148c419419b93da21e44f7418d941605bc50640dd897220d2053c9cd1396268c43a89a48017002c4dd89c88017089c05381d7131607544be81d312da073c4ae80dd033606740d881bb031a002c64d8c9911d9002e00588fa831b063448441bb8392244a0d8c1bb124106760d889308337066c4a040dd839a253a053c1d703aa071c0e781d1133e26844c6898f131225e44bd896f12d2255c4a480dd036e0674494892b124a2464053891681bb24e449980dd1059089e0eb81d5038e26d44db89a3134a083c4cd898912f6259c4af886712c1083e4d289a3131a21c44c741dd83ba24540ab891683bb067448c41d792fe05744c041d5838e074c4b541c783aa075c0e381b7033a24ec49e8935125224ac4928919014a245a0ebc1d1129507560e7895883a7074c0e881cd1299074e0e7895a83a3250c0018944839f25440ac8952839b066c0e3893e833706c40cd892e836306ec0d8891e837707240dd8910839307240e68c99192e23aa0e6c00b11f107260c68906838f066c0db892c833706c40cd891c836306ec0d8890e837706ec0e38c97192a23a20e3c00b11ed06ee0c68904836f066c0ce891a833706c40cd890c836306c40db8c951926239a0dbc00b11e906c60c68902833b066c485819d0362324464788e28363002c478419d831a23fa0cdc19b033a324c64888e4833b002c479419b9202063641388fc8017208c4774009801222ac0054189801222a400541818012229c005417f8012229400541738012227c00540078012223c0054005800a215c003416f800a2154003415d800a214c0034003800a214400340018002213c001415b8002213400141598002212c001415780022124001414d905220944214143904e208c4204141904a20a441f413f9046209c41e413d9026002a09dc67d000d04e633c8006826f19dc00341358ce6001a08fc66f000d0476325800282371924001410d8a72001a085c537000d042629a8006820f14cc00341058a62001a081c52f000d0406295800681ef14a400340f389ea000a078c4f3000503be278800281db13bc00140eb895a001a074c4ab000d0396252800681b7128400340d7893e001a06ac4770005034e23a800281a311bc00140cf88ce001a066c465000d032e23180068193117c00340c788ba001a062c45b000d030e22c80068183115c00340af88aa001a056c429000502ae21380028153108c00140a78842000a052c41f0005028e003841d00090286003841b0009027e00384190009027600384170009026e00384150009026600384130009025e001841100010256001840f0001024e001840d0001022e001840b000102060018409000101fe0018407000101ee0048405001501e61ff800880eb0f9c004407187ca0022037c3a5001101b619f800880d70cf4004406984ce0012033c26500090196131800480c7098400240618466000202fc231000101661178000809f08ac004404d84520022025c1410009011609c8004807b04dc0024039826a0012019c103000100c60808000805f029c002402d813a0012015c09b000900a604c8004804f01c4000402580ca0012011c027000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9e6587827884cf2c2c13341d395b2074a12fcad704bd090e56a824288f32b4411d44599572115e5528455951e114e53c845194d2113e5298447947e0a0e12c8a2a84cb27440ee42598896111c141826513e2273c12c4447888e2872225c9bd088726444d341bb924a06ea164c92303750936164824d0896320a126c24d19150b26164844308963202221c24d19110f261e48c49089e30fa1e4c3c918a510fe21f8c47089e30f221fc3c918a10ade15b8c45089e30ea15bc3c9189d0abe157833717c10abe1d98bec855b0ab419b8bde855b0ecc5f542a185420cdc5ed42a187662f9a113c2a1055a089c59042ad88a62cba150c45116790a1614282a1044e2c7a150c45316590a162288b3a84f309e4142822716390a162298b2a84f3114459c426784ce09e41138b1a84f3114c594426788a22cda0e9c1d304ce1164573426788aa2bd212fc2b704be1164572425f88aa2bca121c2af04861164571424388aa2bc211dc2ad04761164570423b88aa2bba11bc237054203d44fa8278846f111c51041dd83ba0a14133825f13e507762238a1e8377090c22181bb0476077411b8456808f10fc023882a885f2f341928bca86770cec41643ff8e121c141ff82dc881b1a1c3468333060d01160228832821f056c0a9812b021d102e0ac847f08f10fa619183e887fb20bc2c9842e843320bc3de85090ae106260c4821907f90f360ad83cc87eb1e4c3ca840d08150f1641584b307e90bde17b883a845712ec2dc822a82c720ac26b88b305a90586417816110ee058a1e0c83b078a22741e040e381c6039a25fc585106112f61e2883a877b0ef441d43c7878e20ea25cc5e5106512c62ef8832895f161c41844ad8b1220c2255c573105d12a6000865082ff05fc3ef418183022012253c0050d0112960c483fc8947135441544a189a620aa24fc4d7105512760ae84b089371bb441c44938dd220e2248c1331052149211cc0010471121e375883888f705cc3a8447782b6043a039c15900e511d60ab8034828b05bc0a243ab82fe0eaa0bec17d1061059e0b3882e88e7058c417416582ca20ba238c15b09ed07860f0883283c7078c41941e583ca20ca201c571105d0efe2b5882e81c3038441640df81be20b2130c3bf107509160ac847883a3186441a40098012100a07ac261048a27544eb89cd1396029c07a824513aa029c4eb89bb137e26a40e8898d01ba263a07ac82b01ea26e44df89a903a2263405b898e848b26ec122415f82be20ba237c0bb017204fa236c82b0c42123c17c418386521ca41854125906204940c3818288d7293c2cb8a5088d31c5c38d884688af115c49b4245848a270a226c44d18c9119e2268c62837706ec4b14443888625ca232c8390cbe1cf4373446398821f4462142d996d20b1c5b5407d82b20b6403e4461954217cc551445f975a1c345d7445d8b4606640a6845b800a050a22ccadd03aa2b6a215caaf15622a845518a95111a2a321c8c5dd10650cbe183886f062100ce14f885b053500c6019803102f50c560ea8633106220b41ce805b02f50bd61868895060d0146135833300a1093e3848705108d091e36386cb04830bd441d4225862a0cbc188420f872a052c1b941d78a8e15340a041d5906a20b411286391061071e1c8883a836320c428f83fa833b15742af81408337055c215418d8ab215440a041198232142441740bd8d9e1b340a0400b833611640c6819d039e27ec0d882470482002c0e381d503ae276c4ee820f049e263c4c689cd1396257c4b080bd098620aa127c96712f6093c4c689cb12de0364416424f931225dc4c3899d136226ec4e242418482265c12780a71359091e12780a7048e26c44e3800b13b911662238a24833728e451b8459144e066c5144459839e27dc14082ab04c7111c51141cf84c6116412289c7039e091c4d9445993b209144dd89c2848b073c4d789ad041e07460db8992839f06dc1208998836f091422c845b039e074422b81b688b706ec4b24459888625d222bc82d1266017449a445595d2001c5754453964600145924451966209fc5994337905a2f5c19b8bd8889f113c61b87c71871113e4178c37070230e2226cc6107a6317a225cc7d031231fa126cc850012321a123c241133a093422181d512f10906123844b03760902225c44312ed06ee4af81bb105602144b04447943220d42b08a1a83bf077c41944459066147c31985e484172a841058aa2888725bc04889708877272c4e684eb09ca053203ec07d00e510d621884d4885f10dc2b943e990560c9418d83e905f110a63de87b4884f1eec3da442586060502067c8310b0a107c067814c88471dd4469877688431b9441c441f90620fec080858483cf079c41943c3878620ea028c2cb0286014419c441d8eb61d740a0441b8ada20ba1e9c7eb07a620ea0d0c19f034204fa20cc323064a105e26d882a882b07b408b81c488270d2c1a4813e882320e437588d30dd9103e3738838808b077c0f1804503df07bc0a1440d89ce13a4423440b8f321e543c98797029a138427188468813306c3cd8c1c880f1c6438e814c880b0b2c15c44019072053423f82dd0dd90ffe2cf884687f7160441841fb954207ec55143f5890613521f6c7630ec205021f4c48b10710f9e52a8a6a83e72a840f98aa281cf039c41643e5906a14fc30c43e38dde)) (q (ReplayFast.packedGroup 6 0x178641d83df03460f0219fc33f1065177e36a8499048910ae558842b15162a522b9c431033506de0db8573029905a608a81688bbb170460145d7891605322e9c0df10da038229bc1530a6d173e02d83a68b3f1e3c4608788810f188424784a2810b02140434585905e0de42c24397856a0ae41cb866b0f091656165829e8b0b010c0af42298cd212a20f0c83303ca21ac0f04199843e05ea014c2290052037a0caca4f14a206540cc8142870720bc28387bd077d0b3641d82cd06960e0c20942cd90760f4425e83c7034e0b321c1c2cd070515660ea863303c913c6058882b01ba0742231c8390b0a124a164c463182a143c2cf8558839f0b2451e8831105e28a40c781cf148a2962261c4630ab110be21784f08543165421782a0856f118c15b4337885e0cda22ec2c909850a0e2b4845c84f315a413c41bb859206ec1418ac0850b15a414244d78ad2135a11bc2c9046d173616481ce801f06ec164800e81eb0b2407a423b837615a4164823a88ab0b240dd845484d30b240dd8268889b06ec164844c8b9306ec16482831575096616481bb04b100d616481bb0069029e16481bb014d099616481bb04ca2a5a263c00b098d131600584c488ff118c23f43c988c60f22260c463098110fe231843e8767118c1d944f58b2a13d2279c59509e50ab621782ac855f10bc5e482ae8b8f16545fa45c18b2a2fda2ddc4b3096a05022d7c12f08ed16ae09881e48b5307cc55743fd905e0ff421b85930b5112ae41784ab0b5322ec20d45a795420824551403f858a00fc14e427184e209d409f45a5892e1bf22cfc4091845166e0dd82c9006a0f9c12c846b14790b0616082c31089166616582530575020e0418085081d16365ba82d8861b2dc416c40b386220c3413b80b285570fcc41d880d1069002e16482ab0b3228ec2cb858d0015166611b800a8b2f063c513459597de1d945f842c993da04644f741bb8b2a06ec02382c88b2b20bc164804903751646195882a8b1b073c07a458b871e0dca2c4c46b145104d609a878c8acb159441844fd905e05040eb84fd0acd161e41c8663091e103a2c2c8b307c50cf612a823886570cac3a0883883bb0cf44184135826a1e120c9ca4f032629420dbcaa10bf22a8a053c1b7014e07722c1cb710b032d245ae418f949e063c528457f906214543c6810b095915f65ff8c0e8adf15bc418457984c609322b6c8310362147c2b64513949e168c52843a994ee29fa084c8311066144c2568109075115de41888330a2612e408484ac81b7036c0a64573954217f45514407975a101c5d7427d84fa09dc09f4571949e1674528456f8a3e1f3c0d8856d818612b2067cba51769031604e8099018a033a2b5c333105915a6582823f160d095e12b82388acf0efc06484028acb1f3c0d84563980615866098c228ab70ccc197455988fe0ecc1b784bb04c60e9412645578bde0532186c30d112e0c222a9ca7f152912062428244821b12041224103821a040c25c44658f761d4c232454f87a209822a3c8390cbe1fcc207438987120dca298c82b0e7610f4415848f0c56128a232c52b0a6102d641c87f308c902ce05980b5027d08fe331823f107115161bc8043053115060a7813e8a7b20ac1fa852b086e058a29dc5630aca1dc20d0c13f034214d229cc1150a6f04b423b4535822a051c23b45338a8a0f32298c7790eee196c297c505029904e63bb81390ee114b609f81a1021d14ae3cb87990299021e043882a878708f411c4037806e02d40a48474870720ec1e881ab07850d161c1883a835f06bc0d6813e83170d1c1a2813e830f061c0c58142835306a408a81bc8a532ff460842a197e62f3c150452797622efa292cb8f1745148e5c78b9e8a432db45c04479968a2d62133cb4516bd08ee11d826688bb11e41334459954e2aea22bcaa7158111561328a9088a729ec548445194f62a5a12cc25914d5003e0078a46889f28b4523444d801e2902223ca2d148108ee223823b08b22b4a223c28308ae2af2141c26908aa2aa2134c26508a62a4a132c26508a229f2132c259089e29b212cc035088e295a01ac00f0506290a007c26504b228ba006c00f001a055c02b82690069112e19d874a888716740ca845c86fb153c3ac815b0a3614041be43f990221d321fbc8110c0d0a06408852684bb0fe412e424987ee09220dbc1b7050107760db89bf03ba112c4e94265836e099422189c087930f2422644c18792130223fc47f0981143e60c8c288a17305c61445099832309a27bcc17184d13d65fc8c0889e72fe460344f1978e0aba277cbab177113a65d48bb889c32e1c5cd44df97122e6226ecb6516f1136e5b38b7889b32d9c5bd44d7844e2d420e9cac703a5135656481d289a72a7c55944d1953a2aca267ca9f1569131e5398a86898b29d4544400b8016298a155c00b14c10a064df8264836f0a040db8994850326444d5424d98ee0932131cc7718f503d607a8a4a846f03d4524400b81ea002c52641cf846e28c207ac4c504c60aac14080f5039e27e2262c2371469130e11b8a32849b31e4126436f98da0dba226cc5d0899130662d844c88cf316423344bb98ae119a1e4cc35079111fe61983c8887f30c421f43b3985e10fa15bcc2d056d0abe5ea82ae855b2f4c156433797a20ecc19b8bdc87670ecc5f442279626089a142cb110509) (ReplayFast.packedGroup 6 0x1b4322406b8b822114035831082bf0e4c160413b82be161409d44df8b861b7216dc2db0dd2137a287c6e90a1d0b2637482850d020b2212cc5c30da209620e9c2db0dd2074a38cc6e90591166e2e186d10b35130e37484c28a430b6c29044e185b613821dac2db0769003e368800e8477170c368823a88ab1b442e1845484d31b442e18268889b1b4422645c98da2170c2e440358da200d2053c6d1014d0f9e2e183e684cb170c3688264898f170c263400b8b86002c5398a8886df1ba41b743a58dd20e9238bc2db17051c562e18a708e27170c53746ff85b62e12026c83308162114026819703ca04cc256444188821bfc14f44418e76110425145478e76151a388c29f0656151409d829a8df3188423686f902c51c3e3d981d08e1b0fb428e87848e0f10e4219814d07da04d2381c36706ca0dac1b68369042e083c2c588310a3e1d4c35243c790760f1c44482608e0320b4199830686130c2443983108dff0cac09d46fd8a2a1e643524611801a0bc22f6c5c10c21155e2f685568df7023407046f98dbe1bd619582988ddf1fe4325400d807602ec00646ed80760152375c46f060d151619185448377170c3688a7704d2115c0dd812383e62a2a025c82f022e059c02581c281e703bc079877080d32ab453b8452805f046429b4025805e009403441118246044423b46e998ce1fec63442db96fa0b6c5be86cb16fd0b6e41c82db16fd13162e18a7109891aee54d842a8be70be445782d48ad702dc2b583b6841317cc0fc8832840b082410281428b8729940d28a668b5320cc5468a990b51069641a85c3034a20ca197c839065e0c4441583250d751b5e19186d68dcf0a9c14f46e58bba304a371c6df053115063cb877882a305442a046e188b20a0a36fc047009220ba09dc0490945047e08f813b0b3d1b76368846b105e06542fa82588bc729dc0f98a7f0bc51b6619980b106151b5e19980b1061d1b56172830681b31b4406c89bb139600d21d5c3ab10891b4e1ca827b05611aae35586d1931a02dc4c746cf95022a5434146cd87422d8235fc8390e761aee24784208d73199c2cf80a1013a14aa35bc6850d16050235ac08503791ace3dd87788d5f16dc2dc814083ff0b2c0ff82c08d5b20e421088dd09251aae4dd80a68d5323643da46a78f9e1d4c3da44718aba11c2352c78b11aa1e32351c1190ee11a860a9815505e11a7e0a8814f05e11a6641d83410bc1198620b82f90bf2012410a815e8b830c5c2e0456984862aac55f425f8a3e1e42121c5690485074e2b484cf1536074c55784d71586137412f83b5074213a45b0842f16ea13dc5c2866109850a0e2b482828d2f15a412f44d58ad213522b1c56903a5059601e803902c9143e60582851826143c26184091845015605d805508e9137e5a48b630d1a13645c284df172a13a45d2842f176a13dc156856309851a365b1858c8d131d7431243a9955e10ac23083a8821320cc08488b70aed1a0e0f98aaa8d032fec5ff410b8ace042c20144a5879e129233fc78511be1e1a33ec409183d175e2eb88388cf710c40a045fd85ba17f424b82fa8baf175c16f464190721c1c32046798a56199c3c7440b83e207ac42241ed892a102a094c83303da04a40f04677873a016c15846758a3a11c21c0c3810f7a20ba2b4cacd042a2b2a07ac56901ea19cc52240f581ea2972339ca4f14a228f44428a3a8b5f1dbc46f8770868718cc41a404f837a013c0df419f833e0d0c2d74671905e187c1c1466f80b60ccc158466d89060912332c6f911b61bea331ca5908d6196a330cb9518462e946098bb5055a177232dca29089e20bc52c8a5b031e28ec22346558f06302a328c4870649193e199827d076d13d613584f486eb0dd41c4464d905e163c281840280bb0174416464b8a3e1f3c3c24649839a05ea321c3f502c5190632e84628bfb0b740a686670e051706190884489eb0c6c18844d3981e17f2267c4d3099e2a845518a99151a223454540e5893e039425144f387a61f9c2f042af855e13d213cc2af09e5090e1218278846f08dc52e456981ea297a27ac5c109e90a162e08c04844f0a142b4822716a518b61428b4e87430a145a642178f9e0e844184215842a20bc10b862d10550e5e19c83968c7f1e343c487d50cd60ac231dc09b0c7517c620e86408903005431f4093812612022dac73b0c85025604a85f08a73051c29c4537868614da118c23f0461113e22e844e862716d418946478d221a3c0a0464580de2112321c48f0cbe1fcc37842ad97860ab220fc8310f9e107a320c141031a14642d986248c7f062c19e463d887a011c14c463b8a5614143b94639905e10c41c146258a0211c230dc7970cce1e2230cc135029917c604586c50cd217c2308c2c1053d183602b80e68c0f199c2b7814c8bff15b42bf814c8bbf10b40cd4313890a177a06ec333062502de05b80dd105510be21784f284b300d412c83e7031e28ea2fecc1f0bf710fc25d45c797660cde2e38bc1066d03e607c882c8bf320ac17c88ad082d17de2df85bd0281042e085814c8beb27344e580f9105917c620e86570951149e061814c8543149c15045ef96821a8a2f5c68f0339059e417816710ba0592086c5b5093204322f3c5070f7a1dc2240c2d1090101a603481428bcb20cc54584610bc72a5455545638b82158a0f7c1ed03dd))) (q (q (ReplayFast.packedGroup 6 0xdb41b482170ea603ac37e81db06d60d9405b8003105a02c41ca8831042e1d4c1b68367017601ac41d82f1034e04dc099836901d61a940d886fd022a20d417282d705fa06a41e987f1033a12f410a820d04260f640e5880900de06e40df41db90660d0c3fc856d0bfa0cfc0e1c6f70c9506e61fa80850be506c641a848f0c421a04404880707e906a61c9836706da0da41b583750f2a1e4c41a883106ca085c0d48215041a084c3878809100e18c41fa88470d0205cc042840b108a0f2c0df41a98f2a1e4c3cb8835106215542528809100e0fd40d4860b0c621a04423808502e6102c0e241a9906a07441fd84ad0c3a030c42387350bad06761e987f3097a072c0e1406b80d620d20c4c085091e0712035c80d106a0da41b381c710760bcc10b83590ea60e5441886fd0aaa000c1b5836d0312192c1a182570c0e125c19f81a303b601ac416418986ce0db41b4836b16aa071c41d82f3042e0d643a9839510621bf422f8b9d1476302c62a8409016e2fec4198a8d034607cc2a78b8b105a02e405880bb156e268c355845d01ea291426287150cc613443898563150a16a45618697044e26ec0ce8797087611344078809100e2ef418483f5065611b453b85e3157e090c3168b6109b216341da86ff09d22e542178ba509ee2ed415685dd1826308c260836f0af20e9425d843f183e303c5ff833717662e845c88717031203520cec6a50f1e04cc12b85de81b715dc222813501b60e420c4c28308b2114c09dc3e70b12096206acb5516962d741864003800620d203cc65d0a8101d637e80718c82175a036c657081d013e224819c80072334001404b8b3a168c0a64003906a085c1b68367016e069441d836900060f4c25e87f304c20b841c7875305e60e5441886fd05fa0b5c17287f111a60d941b5882d016211bc0ad811508ee04cc30d86a50f0a19a4025808501a2122c0d481bf009e05040a6821300ea112403786b70339012e418855500f206941b3836506d60db41b48217009620c40d285bf10660f640e581c3042a0834109868100de0fd439d8637097e1002025c14100da1cec14f8515042a188c0c481c3009601d40ff406d88220c1416e406b826e11ba001c835034a0d9c1b4883b00da0b9413083cf0a9e0e54418855506da0dac05b838f0ea60ef403880d518aa0d9410b8b9d0d86236c17986fd0d7220b405c80b101760c2455b8475065604ec042848f091609440a6800301e6086c035413b93461aac22e80f5098a1c544188a3b148a198c3898a85099e158c3a986b9042e1bf421d8bbd08be2d545c585550812302c05b8bfb06ce0d941b5836d06d2108432f8b4100d60b6410684d709ba0ed4274842f09ee26ec226813b119606c4052860f094504ee4198a8d0b522b0c34b83a116c22dd437f8b95174a2ed415685dd1826308c260836f0af20e9425d843f183e303c5ff833717662e845c8871716e22d745a48243157e178c36781b90b8a0f9c235813a860b12fc2168609094508de11c846e80db20d41b48367034a01b4247854f082a190410b80d1072a0e3c3a988310dfa22cc2eb8305177a2e7417e840918162e2c62a80b717f60d941b580f31682151414f89a3156e000c5aa82d9057e081422f8a77098e28ec4188513046e1c5454184cf0d56117452286630e2629fc35d84d509ae13741da84e9085e13dc21d8ac30d2e26ec1d0844d16c20f9c5ba84510dfe2aac5ca8abf174a090c5da8b49055a2d742ee8b7118261c5c6118b9109822e841b78bb30af20cdc1d28bff09a5081655082051545105641a839510621554036848f107606941b3836904c20f3c1e583bd01a20e3c3a9854f1166021405b836506d60db410b86410dfa0bcc2eb8003105a03cc037821b119615ba128c8310ffa232c35c85fe81e71eec32f80f30d6e02540ce84490281086e419820d043607ac20a81c5022a11bc11c825704a21e140a18133011a079a2efc137027d06760ce85df028105962e086e2826f045423b40eb90760d6407581c7022a0bc2075c83b06ba0d6423b86e880db06941b3836900da1cec32f854f081d01b61b58545106a20ec0d280b706ce0d941b68369042e153c4168873017601b4195872b0e7e0a7c18882f1022a11dc3208133072a20c42aa838f0ea61bf43528515042a188c304816507f612b40618661029901b605d836906ce06942a7836b0a8a20ec05b8365042e04dc20784870cae0e54418855500da045423782f1077a08e433583570ea603ac30484bf0da119860ae82ca8a2b20d4340880907e912fe37a8417015e032425f40eb8d02128c07580c7029a14ac28a878a80db20c42aa836906ce06941b58545016e0d941b682170cc201b4304838f0ea61bd4368406d816e0d941b5854506da19840d2836706d2085c25186df018e0a6417e832100da083409d84310bee20cc17b87530db91bd606080cb097d1ba617881c680db20ec14c82fd04c20ef41e5807900d9153e41d82d70a9d1b4641d86dd05ae1b4236ec83b04c20f44368c1370dfa175a340c1630dbe17cc37a82f882bf1b9c188406f86ea0e4c0af806e80d70dd41c9806a8b4316840bf467d81821282322c70d028111d636482d107da056c28d878504ae04fa01dc03b08ea0aa414d45c39816303c33e458589760e92035c06b00df170414f406b80de01aa036c2990536) (ReplayFast.packedGroup 6 0x11c19f87f9038617f20c4c4b509660fb4417854b016e085c0c483fd00e90626195873b0dce0c12090c82f0e6a13241bb41018196128205fc39506d6008c1b48835000612dc2b5882f106202dc4168333060a1b1c311854b008e1f9c1fe8070808f20bc2a187bd0c99008e011880d1069008e001882f0046188c41a40239076008c0d281a30e1e20cc41a8633072a20c2011c36906ce06fc2a7883b000620bc1b2836b042e0e3c01182e50d8a1b2413081d707a61ef43a9807902020e5441883fd029a011c195873b02bd011e24588db03b2011a011c121071e0da41b3854f00060d941b5821700460e54418851f105e150c3fc87bd0c9a0ff40d485fd0916125c19d81c906561cec182863d05320d0c05f818902c5076632f842083971c2c2d2404f8b7e013a090c36906ce06fc2a7883b06ca0dac419812105ca091c0e5832b0e76057a0e5c21700061b1441786c903ae20ec1b4836710660b941e387bd0ea604041e980790396122c0a683fd072a20c20e5c003105e20ec1b4836710660b941e383d311b606fc1b2836b0842197c023412190660e3c011404785ca057c19184a3105a10c4023833305a20a6c36a815b054a08da011c003072a20c41b483670a9e085c0ec8003072a20c41b48367037e0d941b5836d105e0cac31e85431076085c3de83fd0ea60efc08c873b06560a7c14c815f054e0c1401182f108ee04cc09081cb0d4907660ec848b03510766001839510620da41b3854f042e07220d4c82f0a861ef432683fd0ea6053433381a883970b2c0ae852a839320bc2a187bd07fa07220d4c83b029a14ac32081a90f1d07263a9841105ba040641787990a061a9408081c8837f203c41a41b9905e164c21b841a83630b9c17683c683530bcc1e984bc833b19841cb418981d212c2068ca3b01a220c20b4c0c705f1000e001883480770cc418b830a8007203441d803b000620d41b6882d0f6202542dd815b05e2003209dc48f0fe60df4079c40f0cae16ea075cb5516820b642c140038076000c1b5836900de20d201dc03b106903162a885190d11013e24c866c809b0a3c0b0403b809a20ec0b481a301d60dac1b3836506d2083c4188555018a04ec1b5836706ca0da410788310aaa03ac06286370c62075410b836d0b161d4c41d86fd05ca0b5c026800307a6234c3f884bd05e600ec39d87bb05521044241848b01de1adc04a804e80770f4c25e883b00760764178821501e504ee319836906d60d9c1b2820f1062155407580c5137618dc318883b05ca0b5c3a98b550276197c35984630f26201c127413b842e0db41b4836706d60d942c58753041e20c441d86fd05ae0b94320843b156e07cc54680a708ba03d426284d10ac61c5451d8a450cc61c4c54285a915861a5c113845f17162e742048c0b009a31540018bfb1682151401d82d90742268c17884dd16c2113408a8137076a2dd409d813309d21bfc36786a5172a2afc0d88ba5048606a45da8b4905fe09e45ae8bbd09ee2dc415687170bba2e446098ba118462ecc260833706de2ffc2bc85c30bf60e920b4c36b06ce0d941b4820f1062155410b88330e06147c3fc86330ada0e4424b852a81df1d4c28d86a50ed211c2062c21706da0da41b3836b06ca162c3a9820f106220ec37e82e505ae013400180ef07a61fcc46980f101e60bc401d873b0f76086c042848b037a0464116814d018a10e43d886b081df20ec17282d706da0da41b3836b06ca162c3a9820f1062000c10b80ef0e761eec32f8075018a10e43d886b081e704540ce813681e308540e840ef85ae190441886fd037103ae001836906d620b419983ae81a3113409d404d906a185c026407b85ba122c208406f896e1c02026c83b01d60b941ca883100060da441a855506ce06942a7836506d60db410b858b0ea61bf4186836d06d20d9c1b583650b1603ac0d2854f000620ec41a8395009a20d4309883b01d60bcc10b836d06d20d9c1b583650b160e5441887530dfa0b9400188350aaa06942a781db11a601bc39d87bb043603442458303012a013c07780f080df1fc43f980eb10760eb41b6836906ce0dac1b2858b0ea6069400182170a8a00ec1788115026e04cc0e5819d0d4a06fc10a80850a2901361e0804d07a617640ed404d86da0da41b3836b06ca162c41d80eb05ca06942a78003106a0e54418821707820f4c1e783cb01e601bc01d804d041a07ac17881d50c12156408a81e3105a048404682cb03121c42026c36d06d20d9c1b583650b161d4c1c983751062000c41a8555034a085c2a2806f007601ec10682f11012201c307804d026e05a409986df0c861a92186c83311961c0c3fc856f0bfa0b74295833b09161044182c32b0e560c2a154c70505ba093c1d186bd0b4107664168333075a00ec1788115026e072c0ec80df05521c44042848f037d013e0a0804f0866053408f86b0860703443dd87530d161a1435b83e101e303c4181822d04a3149c256421b8f761cec20882dd018a12fc37a84390d62106434386d91059076e10b88310ea61bf41728555034a190407981b980760bc409b8133024212b41fd80c300ea0534195815d0b2903ce3a9873b0cbe01d420780d101e503ae1b4836b000620d44168333101e0c1a035c48f0a8d000e41a880d105a02ec035883b05e2069c41a839510621554172800306ce)) (q (ReplayFast.packedGroup 6 0x102413582d916aa2ef46058c2b03ee07a415f828f06220c2c5fd8026861b2a342f18ac50d2e0e845b08b750dfe2e5427785770e2e03ac1218ab7157d0a6e51485cd01ea131438a86ab0cb61c4c54284cf0d76135426b838102c210241358c0b185620cc545836903ee2a5434b81e9057e0a3c1d0820517f62aac5de831105ae2e745c5830c83cb0aac2bc41a1968230ac5fd880d07e631540e9413b96aa07945aa813b03422ef4355865b0e2629dc53f840905b2031c1c6839f04fe28a42e680f50e2a2a140b6817902e22d0441a8c0b08be13144178c2b06362e2c40683f318aa01340fb883303ea2e745fd8ab703a50796417827f045a0b1409d82bf040a0a9c0d08bbd0d56196c3898a7714fe102416c8a290b9a03d438a8a85168220d4605845f098a30ac4068c5507e60c4416b8b9d17162adc5fd81d28057077c01581e4846f0d7c18541f78dde07a411b404d851a01320f4c333105906864078834827709fc41588350276203c41a413b80ea02dc4168333011e04ec06cc32506be0c1203acbbd106a203462a882b08120b64063817502ee05c45a08c0b08be20bc10b8c2b00ea08b416282bf054e0a6c0fb83f306160c445fd83f3004f0b5c5c58b9d05c2009c51485cd01ea1c544d186ab0cb61c4c542882f031e13140d181ef156e074c540882d07ce1bb406c81a1076207a214dc6210aaa20cc31985b103a101d6192831b00e908ee41582dd049e1874273849e818f20d4063880d1075031e0638835101e0c8c1f9826b0db220b2063c83504761d4c063423b901a20ea10dc4410535031e355865b0e2620c451d8a29088e20d406389bb07762a0455b821b0b9a03d438a8a85101a0fcc41584b704d602dc4168b9d06660c1462a8b410b9a03d426284cf0ac6135c35d8ac30d2e0e840478b8b177a20c4605845f1856102409d8a7703e611445558abf04862fec16d408f85ae08ea03ec08f00f9134e5d3856089630b74295848b0de1031e10b8c2b145220d410d8ab7096220341f9882f09a61aac32d871318aa031c53b81f314fe173407a8715150a2d042e680f5098a0b644068c5507e62ef46158bfb0aa115de62a8bbd0a822e442b0cbb5055a0abc2878559866e2ecc5ce8ba08aa32e2c2048c0b08be2d545ce81d2818f134c5c58bbd04d60b6441884091682173407a84c50e2a2a1451d86ab088e20ac605845f08ea01d4192822d03ee0afc1738b5507ce2a045ce8bfb03a501d6415808708da031c03a415f84d6057a258c80f1069129616e852b094a053203ac7f300e908be16b822e88eb1fcc3204087810e20aa10dc835042e1d4c06d40e98b6211d206dc8310aaa20cc319856f0aca129c28f87f91056036c10d85bd0bee125c24585bb014a12c430780e905a9151e3dd865f0ee1057e16b831b02bd15065ce8ba48a5f15fc0c444f5866601ac16b84f4841b302c5fd84090419149e35b81a902811456385849a89f30f9c22844df88aa07cc22c44d384d60b5c18d84f5054e08b225ec2d709e912ee3478094894f1fe433487610c951296333865d094d12665b98716861f1cd4236423b86360c3a07dc9cd01f6272a07fc23b01a903f64e580fd01fd11d631084699192074206dc83310621554319851f01b5076e3dd882b091e1cec32f87f30b6a1de43c983f50be6105c314843908d2076a212c425050507ee297842283eb09ac0fa81fb03ee0cc2232c21f0ba507e6341883283ef2a8455181f903ee0b2a222c285182510961818458841316cc10443bb934628a41dd83e7000a137a20ccb4116aa0b640df416982d2128a20aca29105e20c451e818f0759100603481f315550fae51e817714750f860b7814285932ed45c882ad17420abc2e382c8879f2b0c34b421387d60c8410943bd873a20c214cca590e250a5e14b8298836f144c0db43bb934620ac514882f07ce09642b8843a8383102c0e043af88862942151cb710e2d0a5e1518296875b111c1f34397834e06ac09f437791921ed21bac7bb0ea623243da436b97160b6a1b4c6ab0cb61c4c4198a290b9a03d438a8a8515162a641d48ab715850c3655b830c86870f9c54043318b8208b2186c2a505b50c0e1f38452860301a455583e70b4e065217fcb4b16b90636418818d08490be65b8871717210bb62b6821a85cf293c528819502ba012a034ca8100d1036e06d883080d32a2c2f28a9500d10a9655f8242853f0f9c5408a9480ef01dc039404180820b1414d40ff81fe211214ec26b0b820b0414e427984d617b211bc66b0571084e10984a4845b0a7c42e829c843715fc30c420d89ee17742b084c28413147431241e389f2144423841db8fe611920ecc835101e000c415882d06d60da436c832283af0f640e4c3cb0979070e282877a837f11e429041a98ca608a20c4c7f91062181c325412186160edc32840bf9542082455140238a360c02001c0bf1076008c05b836b06d220d400182e500dd000e00183951061000e001882f106a02fc41d854b077604840d281a3106618cc3d287af03720e3c0df4121871e02fc1b48023106a0d9c0c4854f000620bc1dd8217105e152c3de81a90fda1fc424581c9101204820c4c0bf107620d4001882f0a960eec0c481a5034620cc31987a50f5e06e41c781be83130e3c1b48367017e20d42a7802306d20dac001882f07760d940c441bf9066) (ReplayFast.packedGroup 6 0x2112013c41508a6009c14180d50e2e2e5c277842f041a0ab45da8b9d1749031e18e8308815b1a2c342880f177a203415588091192201c5aa8a290b9a03d426287150d56196c3898a85099e30ac41880db015a1abc2fb8ab70c1e184c53b8a8d0b52158c56185e30d2e2afc11382430c5a2d8426c858d0dfe138406381f30d5628a451d8447106220ac39d845f078a0b642f78b4916ba2dc438b8b9709de01245c9852108f20a0c22c845313760eea063c141031a146c35284ad0186023a056c0db10621a2c342880d1076202440381db034602b4406880710120aac06d88d7119220ac33684951056120c418873b0dfa031c41886fd107620ac39d861d0c160aa425f8411094a053416b834505e6047a063c3c508721a6c25240ad8282146c35284710232041c406883b1012201c415873b0cbe03bc1fa8793096210e40b184170476085404283e307a206f2047c82b07ea14ac24585f2800f1d4c41a8007101a20ea044c275011d01de05c808900ed00de3fc80368093315426940438292051c09f403f8b920a0a013cab708b1001e41a882f042e001c021832304d60a5c1168381054e0ddc01380b70e4a08da013c82f000e0c8c41a826b045a0a9c15f803f16aa28a42e680f5098a1c5401381cf0e262a14605845f015a001c10b8835018e218c417804306460a5c1c0826b045a0a9c0248075105902b653b820514fe203c5de840905b20fcc25e8b9d17162adc0d0407584d60c8c36b889d0db101261bb86a9009217ac419822b105a02442324049862617ac1048646800f001c135882b018e20d44178095009202dc25b85bb105a056c19983f305ea023c1784049842e20d4003837707022d5416c8b411452173407a84c50e2a009c0e78713150a133c355841515021aec26a84d709ba031c1c6839f105e30ac03a8a77042611440248aab158a1a5c1d08b6116ea1bfc270880d101e0fcc0af8b8b18aa1024605845f17f6046a047c1490dd901d610b8835000e0ddc204838116aa0b645a08a290b9a03d42628715004e073c3898a85099e1aac20a8a810d76135426b84dd1816117c615880d18aa01d441a880d18aa085c0038377070209ac41586f90f7210245aa82d9168228a42e680f5098a1c5401381cf0e262a1426789a30d56105454086bb09aa135c26e8a3d105e031c0c78c0b08be30ac23083f3101e20240af83f5171611d435283b50a2e10ec4dd826515562fec08d407590662a343678ac50d2e0e845b08b750dfe138440783f302be2e2c5fd811a8083086c41540078812302c22f8b5505b22d0451485cd01ea131438a8027039e1c4c54284cf0d56105454086bb09aa135c26e800714ee11442008ac50d2e0e845b08b750dfe138441780c7071a0e7c020883303ea2a342298457048603ac38b8b9709de01d42a08bb5177a0ab415784f7177a20cc1c6839f03ea10246058c2b173a023c5c9841905062adc22c408f97422ecc19b82851826308c1d983c906de07941d28467056e307c6078bfb17fd01d6407883480832d5416c8b411452173407a84c50e2a009c0e78713150a133c4d186ab082a2a0435d84d509ae13740038a7708a21004562869707422d845ba86ff09c220ac0638a3d105e063c41a845f042e30ac3fc880d11920104403880907e626ec03a89cd07ea1a943c785170cce10ea03acbbd18aa06ec12180eb0e2e2e5c2a084ef176a0ab4157820c80830104354404995422a8c105820104f1001e063838d073e218c41a882f00ea043407c882b04d602dc416833301b2023c0568621091e1fcc208840f0e161c2432b85bb0d5e1a4c31285010412078c34a81330ba20b4c41982dd07ee068c0f080e30c0a0f642758007094201240b2837f0539046e5de82d916aa2d04562869707422d845ba86ff172a13bc21784f70986308c60985dd055a15045da40f980ea20d44068c55105609ac5a08a290b9a03d42628715004e073c3898a85099e1aac20a8a810d76135426b80c7071a0e7c4318a3d105e063c605845f042e30ac20487f301f220cc54681f50d9e2b1434b83a1105a26ec199821f100e20241f987a302ce02cc1fa811b04d6055c0548087064a08b418882cb05e2051c092411b8276046c3bc413b84d61a4c34a828110560fd4352813b0845059e5de89a3168227342368455064a115c1888bfb04860b5c5ce836a827703b4282849081f3043403a8835101a3154415862104d6009c0e787130d5610545408a290b9a03d438a8a851682131410b8c2b0b6208241f9882d0666201c40480f906660fcc2308409177a09ac16c8b551816117c0548087064a0c4455b82d7173a2e2c5fd81d281f303e41fa846d0e6a0c141d1862f09e1045628b84a4821b232441a40f98ff204341ea878e816720b407c86fa80eb203c41a40418d221a3c25b804f0bee191c33a851d0ece1a9201bc04f0c89009e41780270086031c0b6817902e220d42aa8217042205840b38381022a0ddc35483f304fe00dc19182f1045a0a9c0594027906a04ec10b855507e6203c3da838102be031c1c6839f02ea05b40bb817902e2009c09d8095106a20ac1358b55101e0df42dd8074804f2e2c5aa82d9168228a42e680f5098a1c54355865b0e262a142678a7714fe1aec26a84d709ba0ed4417838104d601044068c5507e6203c22f8c2b053607d4186838102c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1214024882a818720d440780c3105a01d2061c007000a0e7441a88310c661a2c34285f70f5a09fc406880f1192085c1f9882b0e76013c35b851908e20fec256811909f6017406182dd01e202dc416833306160a4419c40f181e205cc0b2882c82e7046c0b9807082cb0ccc19c829102ca02ec185417382e610420bac82b0e7610cc043417387a61ad20b3c48d092e12720a4c68b0d0a17c41de411b8a9e228408d40f984d60372002c82d106a203c03a800481ef029c22340f396c200ee5ba80de800b00ec00281a310650016003839d105a28a42e680db00161aac2278a3b088e034c54284cf106a20ac40688c9101e00ec1f9882f185620c43198bbd034a2d0413580f71716001431084f101f203ca002c2d916aa20c462a845f14ee068c53f8ab715162e7454d842b152a03a41e7800509ba0e841528b49029105960d5818b0356069c138813f05e205920a3c2d706360c22092c2f10481046e16b837a800b10041808aab07ce00140db403b807620b207bc26b097a0c6c07b403b9452173406d800b0d56113c003839d1476111c0698a85099e0fcc4178167106a0d4c406826b01ea00ec4068c55066612f45c58bbd073a20c416c838b073220ac5a0845f185618cc55b80e902e602dc0638a77023629fc5ce8bfb024a2a6c21583e7079e051c1d082a509b62d241da868d09d2037c2178ba5176a0ab42ee871917fe0cdc5d98ba117220a8c5aa8b5c82e72adc19984bd177a0e74418826b01f22e740798c5517160b641c583991682117c615811b17f604941f38a81153610ac1e783a109b60ed4274842f028e0a945a4868d01be2e945da82ad0bba1c645ff833717662e845c882a316aa2d7201dc83307be090401d810d05fa08b416282bf03dd00ee199826b00760c2c190883307be0e2c1cc840b06ba0782079c6330fe6123c03e80f3018d059e407883482932d845ba80e109d20522024c82d00921b620b2c23906ae071a0afc3d70391046e135808f02360b04198414996ba037c1518ba50591051e53b8a7f08a2100209dcba717690496527819714a1048e41983df034617840da81e0807f29dc13486e1024600fa08fc3d10bc1046e1eb83cb07810436419846f025e0782046c1ff03fa0b02022c08d0089041e04f80990bad013e259804e82070ebc527404b949e012c52840ff85e20bd207cc325060a03de153822c81eb0b8419e40d98e560362077c4d5044d03b62b1822681d7135426b40e98ac6135a073c36f04c5038637f84e081bf1bfc5ca40db81ea1c5206acac50d2d034e52d871280df02dc03740c781d220d2062c1d7107502b625b856a8127027c31d407f80fe024a008c0110901025e3ac8208811f0dfc109408588d220d203ec5b3018901ae035883880e716f43ac851d0a6501a626f828280930c7c05a402787da149a003c835004e001a01bc7f90a5d009e406883a800f20d4003880f105a01d2003c007106a28a441786ab0cb61c4c01380b7105612cc25b84b511720fb429382170c2e185455b8049101a0aac41d81a3105a26ec075815b006e2e2c2e680f5098a1c5454284cf0ac60fb4293855d101a315441d82ab1012201c0ad8097177a20ac39d89a31816117c6158bfb09ea1eec1ba840914ee038c2068a7f07ea1e5c5ce82f10d76273456182590d2e11442008227157e090c31682db0bde02242508831031a122c28d8250809320b41998b550b9a03d42628715150a133c2b1821707da03ac2ae880d18aa20ec155815b012e26ec5de882b0e76268c22f8c2b10662a2c06d87f90c8a19d428e8a99031e218c333839109720ea421d8091092e172c561825901ce037c0a68707173a29dc34b806907d613ac1138abf0b9212841218283010a18b45a580d516c21a3438b84d90dfe2e5c27084ef174a2ed415682af0a1e0cdc5d98ba117222e2c16b864f035601ca013c753106a001c10b802706e900de03e864e804f20d440780071012201c10b80270c1e1a1434586af11ae20ac39d808f0d6e120c06983c50be610e434d83f50d4a108c08c80f705ba129411a84e30a1a0fe422582fa804f085c41a8007015a1a2c34288d704fe20341558809100e203c0138141011e085c41a80070d161a14406880f100e2024155827f11ae02b40138141018e0e341cf8863105e063c46486ab0cb61c4c4158a290c3a182c55b8037107607cc2e680f5098a1c5454284cf14ee29fc35d84d515861a5c113882b0c3a08545de8b551346117c615865f01c2038c3cb83a3087605cc38282d909ba20b44dd825908a2100455f82430c5a2d842c686ff09c201240d182d707a20c24177831d038101265c58463172a03bc3b484ef009228f433a8b91151a03fc38b408f9056038c1fa808f0872058a075c5110d4a041c23840e38d4a03b421140e18f32144435240378e7620cc3fc80370a3a0e4433586670dee1bcc3528497020620b40a6833305721b041fa847b0745031e404880703b5009e4318b551452173407a84c50e2a1aac32d8713150a133c41582171856013c241866d10662a342d48091105a1354199821f01c22adc5618697044e076c2f18abf048618b45b084d90b1a1bfc27080270c3a13b42f94027907620cc0f98a77151a2ef462a86ab10561cec22f8bfb004e197c41981a3043e0e341cf81750dfa0aa40f3849b03e207ac16b8225018e) (ReplayFast.packedGroup 6 0x155c16e8167029906a63b081a883eb0de40fa4109906620c419f84970ff2147c084856d029a14ac333879083eb09b42c541f184e604f209cc5070f7a04e20a1c599028507be0178067105d05de39d843d0f8605da0f5c63307c9010635580408393166c12c882e82b320e439d815882e707244174123824620ea058c1731069028e05180b080cf09b4033419786f2065a08dc11b1075057e0af883a81e303c441c41078142041a08fc11f107506a636281a883d30ee441d410586760412027c6c9009d03461f88273028d006e010801f003501462a18428808b14ac0a686670b3d0066094801910660114028404181a201020a9c1531055079e15c88630575079641d83970a9d078e41787bf087a0e1a0f0c5ad08350276050809d0f9e19e20a5c14b105d076613d81d883bf20bc315838283b30e543374029905a0ccc02d802883a721fc0be41ad873a016c0d6867683a320bc311853f07f9073e417853f0c9906de0da8834808328ec418882f144e11ac1d64033806601020d9c6310c6e093a0b6c133095d05ae0b6816b056106c610b81cd056206b644982b2833f29fc2d48a9b0751065621e87c30ae9064e2dc824482ab20ac39d83c4803b0ca42c8401b949e29440ca882f08d620c40c981548033006400d801d00a10616199882c827b05441bc8372821f0cac184402785a2009a082c66b056103d617881ba81cf195c29d40598f7a1d4c02c40d7876a13a202ac2bf058a0152061c2230011025612982bf057902360c3818480bf187c283840280b3140c3cc842280ab017c04640318eae030a017c02f101a20ea017c80f101a20b4199827b036a00bc1a4834b08de06ec18586a105e2015414785ce805f20b4199827b036a0e543d2805905ca0b8435082e30f62201c3d787a9101200bc4168074805f20ac018882d012a0b84237882b04f606d43d787b10d421e942a5806701ae0b84237815b0176188c172833300b6013c1cb802f0282195c07a84a881af20cc10f819f035a06cc34c409584f606d44168333061609ec0da83950d420dcc199805b051a0ce2018c1db00620e5413d86a106e60ccc05b830b012a16ec14a815b01ad00c607380bb08de20ac31183950a96016c04a8067039204141cb8833036e087c08781530f2a00c409e821881cf20ac13d81b5105a0ccc18583051056188c13d81b510121ebc403839506e61e94199805b03a2054c419829508460154073413d8e6a0dc2073c1190a59035e02a82f080c71fe40e540598f4a1ebc031882d036a073c415862304f60ccc18380b706120cac2a581b1036a20b40e7882b04f60c241958333060e02dc02c882b0c460f4c36d83c7094620cc218807305a10166311854b00b2039c21b843103220b441f480d702b613fc23781c70846095c1798665027a201c0a941b183b206c4199805b03a106c641983c703620f4c32081070321041631187f903a6072c2188105094a0b1c2e741db8cd619ba0ecc82b0392083c1bc41d18ff220ac31188070f5220240a9878f01eb19ac36940e7905603940c881c900cd018e41681b5039e20ac311827b06660c1c05c80b70a96016407a81bb00c61ebc3d2815b01ce04b4419831503a206942df853504c214dc1e981190ee20efc32b867a83af0b1c15a41c18cae179a0dbc423023214dc23b81330d490646295877700f20e12085c10b0eed05560c8814280b30164406883a80a7014c15a406382aa06da02fc2070406050a02cc27b07e2016402f82e9072a20b402d81c100c608c4125825d05c61a840eb80590d4220b41a0858b0512173a0ebc233057a0a2c144805508260dca0d9c1b303790706199882c826b20cc10f81c080c3069c29c405987e209ec416805900c20d2c1a0805b072a04d20e9c073009e05020e4c43702c6032c25541538a7a0fd424585f8826b0ccc09a806305d60a1c11881c90579016613d882d06660e5433785cf00b20a1c144813502a60dca0e7c27b0ab50726119824904b500be0ab843105e200bc1df41c58862058a0e0c83307be04c40ef41bd90660f7c2d5406786f2083a031c06300ce0af20ddc3330dd506de0a9813e836b0fcc406883a83432aac06a419787021d4c1bb418d8f1e230c3c540f3874203ca058c09b0a0a02c20bac82b096a05d20c1c8db0d7d03865ba80e082f300fc22a84610dc105de32f86b0816b000c05a882a82e716ec063415982b2175a0b2c6b7084d03d613b80f482b3196423140fd81fa27320a4c62d16c104d623780dc81e3122c28a400583b20012073c1ad05ed030e32b8228816b09cc2a240b18b62155c2e8408387a61f9c13040578a3e04d2024c0e70499001e41a85b10c660742002c005106a001c10b8374800f001c0248833000a20d4406880f07e609fc3d6805701061fcc280854681071adc0ac8485105a0ccc04182d7076e0c2405d818b0361015e02b882c810701ac05a86d91055015e1f98007000a20d4406880f009220cc0d1811b0f5a09fc1ef865f0f7620bc02b833307160e64419865f0db208440588183064e0c6420581e106a213cc35180830389015e41580c3000a20d44078007009220cc1f9880d112209fc1a9815b06660f7c07a81c708de0bc4185805705220ae2061c73b0d6e120c207835309e5012600288350092085c1ba4049906a203c002800707e609fc0618149009e)) (q (ReplayFast.packedGroup 6 0x7e412c8101047508d601e823485eb1d4c03c429b852e0a1414d424b819e0ab407bcbfb0812092a05fc227001e09042d48a8d006a08ec07b80bf03410bce5de855908890bbe407883485d7036403642a5983e0baa151c80f106906362fb818c849713dc1524215849600ec06782ad055e0bfc17c8ba10b8e1114285829100920a0c10a82a2814f089c05381d88547309415142eb984a10fa146cc2305190ba661182a285b72ffc294424b9696092a148cc2b0521038607084ee85570d0c35d410f821e20aa103c5b1040d0656311819484f7155441a40c38736030a0fac333097905460a881f483bf1b0c36a4167905e152c41c80a303be09ec21b86c502cd01b641c87f300d9073e1a081ee833710b4224819a80e320bc31183fd039e01c203dc07b107106360c6814084f716c441c848f0c461fcc28385d101461ef4027854b0ce218e427e841d0282155c16e83cd0cba10842ea84c9018d0956199826b054e0c24102c39d00b6004412a827a82cf20e416e87f30c8208140b34101803603ea064c0c90201091e361824705561b52164c9bb00810786417843703c102b6056882a858b2d5413842c180ba041215ec82f0c560af2007c00f03b10af62a68638831b14641e6414f829e0632137c82f09fe09ba0f4c83b0fee1d543f386c703d108ee11d8a94857718ac28382d2856f14c451442078ff2147c31982068567025c2dd42ab817202ec0c542a990721c2c15441958b1e140c29f81948553122c210415982b220e213ac06104e90a9e135808901e9097606d8294849b2d5436641c9947607244184103947620c44178a290436040a03dc07b0299040e1818589020503560d0825d01a907264178a2708d609320acc2dd02b1040e4d1882b060615c40e48103014210ea117c273045d076611381d8854b1b9414dcc2b0535029e05380d2854730ac1d940f396aa03ca10acbfb0af9029e2cb8214801f029c2cb800e85370a44611804907660a0a14bcbff052d0a1614285088533177428442978bba3052005c00b09a10a5600584ce8523315423f428d98aa1302141cc550b09084e3ad821284bf097c41c4253901a20d20f5c1eb1069030e1f780c2812b09ac04a41fb896a07ea0d3c253105504de0d381368477034c11d41ff83fe0a0a007c00f05310a0e14c80a7148a28a451e87bd0d4d0a063a987b70f920dda13ec3b509dd09ee14382bc83f715242b940798fe601e429581fa84f3197421040578f9e015a13bc9cd09d6272a0dfc3470221064e5a081be82ff203441d4139892a11f40c9408d8f921edc0bf402b80560232073c41d01cd042e417854b0f7a141c09c810a815b09ac056427581120bc2106c52b041908d611a8b9084b32a3412c883281ef0d0c07b4233846619da087c06f021d030e1ed83350185084e3fc83a30cd21e3c0a7c2130266053a138c14904c5037e5a480de821f043c251425986860962134c34309f102be06080ae84cf203441d40df8496037a057c0af05a908ce1ad83630465094e040808b04a509964198a8d03e61092131c03b05b1096654a824583e615a2115cb490489048636a81208453017412c403d9696099a01cc03d007211ca081c1c9060617d40814095873a016c199809483b3034c1158a2881bf037c5aa8b5c802f20b405d860c802b005c00a827d03b102f641c80bd0821034e114829901a619cc10d4233846620c2130c7fb07be1e3a12fc7990a560b74246825a84bb07cc0c1425b90721fcc2494135906606bc09a425980b60fea129c5bb0c4610d202fc05f105d094612085a8849b086c181418395160c0a07bc833151a07cc54a81a0814f029c14c80d30ce603da035c8390cbe1fcc0c1806a8423131c10840ed8016090426785a901d9003e0ff800e81bf2ddc06f42238c5a088a125c62d16c509261d08222848b0e845b140d5955a0352121caad0549036e06d8a828483036c542400b81b6002a0e4c1c908a508ee0e48a8084531aac22742278d561172053c0a7089d0666113883a80fb01f441a417382e620aa0a7c7cf033104de0a7813683db1b240f641a98d0a06a2018c6c500610846267821081db0f3c0764211845203b20ffc0a708b9074e4198a8d03e608420a5c02f02950736057867c8333073410b883102fa21fc0ff40fb8bea03ec22d843a826320c41ce81310332087c02d81d2846f1084356801d06210396415843d01c908d624c8b5508f10666418805b073a06620bfc79302fd04de1a581368467074c0bd412583160492105c353041508c65aa84dd05b1082e1aa82b083b30ccc105406583b209ec199805b00ca0e9a115c831147611ac10a4229833e0f3a113c1af0481089611f80b4808301042294061868e0182111c4d916aa2d8210dc6ab088d028e310848f0fe6028a07fc08901fd01f6319807d016106664188131033107e60fc82a4843317d407d83e108750856522829884271e24470878684232a64557420f8ea61f3c3c6420d8f9e097a105c2550ced0826406883a840f05342ab84970bd1081626684cb0821050e28b87990ea61e22096c831025a0e740bd4125824a20ea004c3930011014e165839d00a6050a004c3dd001108063bc88bd0ee9025e2ae809683ff085c32441f78f9e1bf2011c5b70ec6008a0cdc691033507d61a081f4817f29445278aa1154602fc300844282cf) (ReplayFast.packedGroup 6 0x33c15682990522012414182e9052e171c5d082f916aa1602005c4e509490006177883502fe20d40da800103ea20b2000c82b106a002c0008166800f004c05c80fe800320ac005882d106a004402d833304d60b640c78839000205d45a08ab71346089c25a86210abe001c51e80a704820a5407488070102022c05886350c5e07542d883f313761fe4230880d08be123c5c58bbd0ea6028c3f98b5504661374605802b029e19ac33381b108761a9422685db0baa0aac54585d1079e0a7c28386cd0ad2098c514827d02f22e7410a402b90560fd418783a2800320d40058011105620b441c804f091e025c13c816705a2050413f82f700021cd439f833300b6036405b80b908de031c02181d50c6618bc31a812d0425004641586211062155431980070ade20ac41c804f096a0fb4247809705660b440e1400b906a06d44dd882d066620d441c804b02ea2d0441584b50abe055c1358833101a123c55b8bbd0c421fcc15e8011043e016c0c7802b0d96236c0ef810f06120cbc05c80a9085a10c400e823f0cba07fc514846d0166002c3a9882b091e027c0b7803300f1002e0058c0b040a062c0cc400b9346089c00580e904a20f3c12489bb106a20e4406845f171620ac21d803504b2037c036402b905a004402d8833043e012c41582bd10721fcc3a989bb066620d40ba84b502ae09ac16c8ab7177a00f419280d9061202e417082f1173a06bc021812b005620ac15e89bb1346089c0058835107205d45a080e9096a055c419880d08be2e2c3108277085a003c5aa816304a2137405983cf0d9a00ec0fc8c0b03160444029402b80d2024c02c823f000a021402d8833043e00aa042c1f702f501a641588390fe619044d1822700162d0407482d9106a203422f848f17160b7421d814d04b6003c0ae823f04a208b41e782cb049206fc605806880db2e740fc406981e607e201ec8390fe620ac247862108da05a416f85870166041c0b7803385960e04019401190721d4c41683330096055c1358833106a2034415883100220c9406c830901720bc401e81f7031604bc091403d905620e43f9882d04d60044192830905ca190401e8bbd156e20d402584b513760af4036845f17162e740ab883305c206bc4d1822703b209441e78831147605d45a0880d091e0b7421d814d04b611340ae823f045a0afc16582e704b2037c0fc8c0b07be04a201ec04b02ae20cc416826b10720044192830905c206bc5ce882b0666036439f8735156e268c11381d904a20f3c41887cf106a12d44dd806d14761fcc0ba8b410abe203422f8b8b177a188413b8513089210b4226816304b2139c06586f5019a037c2578637011a07e432a83f5049e211c605818107be180c0864011956e268c11381d904a20f3c41887cf107220b441a882b009612d44dd82bd00da28ec3f98bfb066605d45a0855f02ae09ac16c8a8d1066203422f848f17162ef431081a7010e05a451480a9014a04040cb828101be201c13e842f010a1b2c46d823b065e08fc01982bf04320b9c034803d05f204ec15680f71816091c00881ae810b20c441c82df090e06cc20f407f839a0324257400b951a20cc0f9800a80db089c0ec8251079e03b4111824902020adc5a0404b906a06d4415806b168220e43f9882d05b220cc41a880d08be123c5c58ab7177a1884113804b043e01b42db837d0a0228f40d182d3014e2e740de825101da302c1e7824903f200ec5aa86cc80db20b441a882b00da0214415806b16822adc1138a3d014e03b412883cf049220e43f9875305b220cc41a880d08be2e2c5de81c116aa20bc3668131173a01fa042c5bb028220ac0358b41156e089c0368a3d014e03b412883cf049220e441688330fe61d4c16c8835101a117c5c58bbd0c4216e40f6810b0262302c5ce81f9049a00ea03fc03b181607e2036c82b10721fcc1688641009620b441a807f137620d441588390fe6190402d8833043e01ac5a08753066609ac406845f091e2e2c55b8bbd1346089c000865700da070404980d9105e28a45ce843b017202ec237818f0086034c01a80bf035e04ac076825904920b140fc8c0b073a00aa03fc5bb02821f3c3f987531056123c31085b903da01fc042810b0122202440386310af602240c980150269064e37e86a5029a064c1d1402b812a0f7c01541938e6a05a2025c82d066609ac4158839091e20d4418837d05a20aec5fd8bbd171620e422f882b00d62d0455b822703b203b412883cf04920b6441a882d10622d54366803b04fa10bc4dd87f306fa0b443208a3b0ea61024406848f0c42012c41c82d910562adc5de88350c4216e403f8085012207545ce8bfb171620e422f882b00d62d0411381d901da09441e782490d9a00ec13e842f0fe610244198835101a123c06781f9055a302c14c829100920a0c17482970b8e2e8417c85810346040412f82ce8097050432b81c10126096c514870b05ba04040258b9d0b02064c06782f905350aee05b82eb0b750a6e29282ad0b8e0a6a12fc2bb1451070e41c87f30062195c3d1825b04be070c16e41f997f609f40fc4193951a20cc4d1882b05b209dc0b480690e76064a17bc09700da050213cc097049700c40a0423b90721fcc13c4107907220ac17a87f3020d07e6217824a820328ec10d81d9106209642b88a3b1346086c0ec8a8d1056))) (q (q (ReplayFast.packedGroup 6 0x1fe4416800f00b62034199801102de0e7401581ad0186049c19c820b03b60d3c1b082c3058e071c17281cb094a07440b981e10ace05f405b8119043a0c2c0a282030b81001641a81b5173a00040078011156e089c53b80db1452034c0cf83cf042220b4417883908be20d4406833317162ef400d800718162d541188005147a086c009827103f1003e0058839106a1d4c41588310f9e1554319856d0aca1fe4027800f00e60144055818d05a20474019400f80161fe441c801102de20c43e788350aaa18cc2b684071346089c0008a7701b607640cf8a3b101a2e2c16c801b0ea6102412e882b1452086c13480d501de2e745aa823101ae2adc0098015000229dc4d181d90022006c51d8a29043620b455b8013171620e40b788310f9e002c41a85550c6615b42038b9d044e036c0cf826901aa0974077823101ae2d5428f8229101a0ccc16c840910560ce416384a5014210ec4dd800e802b027421d89bb001d001e13a8309062e018409380c3011e022408b801f0042061c183800708de062c0e383d7069a0d641b08145047207f414982870755004641a880f0021004e1348012802320b4008883b002a051c0da8834802b00643de882d001620ac41c8333006a016c41a854b0c4601cc027803d002a085c3d382b500620b1c16585bb028205740b98431070e129200acb9d171620e422f82d900021d4c00c800b002220ec41a80730a9620ac0278b55156e089c53b80db007a289c069821109ba067c1e783f3177a05945a086cd007600fc00c882d002220ec01a88350a961d4c0058073105620e40278165007a20241f988070c46016c19980c3073a005402981ad0672082c1a7836103b6057416182c7008602dc185802906420a3c143821d00aa0a741e5815f065a0e5c0168025002d010e00587f90ea614f40b981150f2100fe60581f8807b004441d83f30032002c4168035106a01cc4158839009e188c3fc805b066600ac01e82170f4e076c15a803102860b1c16585bb0282057421881fb094a03040b1403d956e089c0008a7701b6006441c882d066600d402d8011107620d440483f3005600dc51e80a7033e0f3c6058b9d0ea6002c039854b1056013c5aa845f05b22e2c5de825d02ca2d0407484dd0d9a00ec0fc40379056002c027880700e6188c2a587f90ea6147c253863f0b7606341fa81c4806b20e400c88310f9e1d4c0288543001620ac3fc883500e6013c319856f0aca02ac0c682d10cd200ce031820c8033004441d882d0032051c0da88348033089c0008a7701b628a4069819f105e004441d8bbd105a20e45c5845f06662e7400c818f156e08441e783f30056302c5aa8231000a28f410d8269002609c40fc400580161d4c377866b03b6079c0b58171009a0c24172800505160a240b0402b84ea018412a4019905a0ccc005875310621f3c28f88350c6615541148019173a2e2c41c845f05b220b4008883b16aa268c51480d3044e000453b80db156e084426e80d7001620c441a85550c6615bc3e7851f045228ec10d833308120ce416382cb02ba17d4252857104d2004c4dd800e80331bbc00c80368027091400940198cd6057420240138306090a008c80d1069003e1138a7701b6003c0cf83cf177a004401f82fe802309c406782ad055e0be45d085c707e6004a005c00b101e20d2005c00b1076203441a400b80160fcc0fa882c8017002c41c81e91069002e41a880f002220d4005882d00b620e4415873b0ea60ccc13581a90066089c0008a7701b6074c12e8a8d106607cc005882d005603bc0088835046220e422f833300322d54415873b0f762e2c3a98ab7173a20340da88c91012201c01a82710ad2154c06980a7145228f4311843d0f9e05540b2815b01c603fc05b8152806720bc13781e30a96188c21e85bb02e605540728165094a085c0eb40118022203c41a40199066087c0d183df012a0062008c839002207a441a4011906a06d45a08227000229dc06d81d304ba03ac416802b049200445c582d9006600f401d8b550d9900f60008b9d066620e422f8833171607cc5468a77006a289c0698553156e15a2019c00100222d045ce82d9044e29dc06d81d304ba03ac01582491072117c5de8b8b0812037c13e80cf0066171c5d082f916aa160201ac83303462ef40058089000e07e46058061024900ce5de82ad055e004a015cab7079d00464068834801720d4407880d036a20ec00581f51059002e419883500020044418880d0f9e0dd434e880f107229dc54689a303b2154c0f9822701b6074c0d0825d01de1d4c118845f17162d540da8bbd05b220ac55b856902920b1407089bb0056302c0fb8b9d042a1b8402089cd139609dc005402b906a20c4008880d000220e4419880f14ee2a344d181d90aa607cc11380db03a6068412e80ef046220b44dd82d916aa20ec0d181b5156e15a40a4845f17160b140708bbd081220ac1ef812917f62e7421780cf055a0a64148804905060ba414b85c717420be417f86e1020601040ca80fa802320d4008880d1075004641a880f002220d40da81f51059004e142829100920a0c1748bfb052d004641a880f002206d441a401180022ef441c845f10662e2c0f9822714ee036c0e98a8d03b2154c0d0825d01de2d0412482d908122fec008880d1069004655b856904560b14070842f173a) (ReplayFast.packedGroup 6 0x3441c845f001e00045ce8b8b044e29dc06d8ab703b208440cf83cf105e11ac51d8a270436004c11180d7105620d431180470f7a07441c787cf04e615543a9840909e62fec038815903221cac5a08bbd01be10bc06782ad053200443fc851f0c6617f403182c103b900465a08bfb0436117c0078b9d081229dc13282351742171c14b801505b60a8420c8522801b20cc3fc851f0c6617f40ee805d020a018c00c400b800e20e40028835000600041a081c707be20cc319836106b209cc2aa81cf0aca01740c282b08013073c00040078002000c1a0827305ae046c00381c7035620bc1ac8361078607c2003c82b106a188c002800100060d0400b811b023e06940f58832800b00040018831106a0a8c002800101a220b2002c1cf1071000e41a880d003620c441a8003000e18cc0024007906a006c00582d70006003c416883110560744010815b000204dc09987530f9e1a943c98007106215543e78839105612dc25d872b0336050424184bf017a01fc31381b2800f2ef441c827708be2e2c55b89a3044e29dc06d81d9033e0f3c1088231173a035c5aa8c0b081220cc54681f30aa615a413880cf055a0abc27b8bfb0dca00542be85c71742004416486e080071d4c00d883103ee20d42aa87cf00160b5c41c82e105ca20b4199800104e62adc4158003101e20d2001c0090ff2013c377851f094e015c31985fd008a083c335807b004608a4082848b01b20ae4003836706ca0db400180b708de0a2c089815b08ee050401c8809003d00265de800f05ae20e422f8b8b1346089c53b80db03b2067c1e7821104622e7406b833316aa302c0008273081220cc54681f3034600242a9856904e2033c15682af09ee007437081c906f2023c006869f018a0e2407e89bb008100765de883908be2e2c5aa8c0b081200445d082f30b8e00545fd857c8017006c41683331062000413988351056009441c87530f9e1554013800f0ea6006c41881f7106a1554012883908be2e2c415800104e620b41998ab7044e29dc06d81d9042208c45aa8c0b081207cc0d18bfb0016203c41a400b977a0c24183801d017602e45ce841301ae071c041842f0ff613dc04e843b0052003c2048c0b08be2adc1138a7701b6067c1e782110462035c21784f7106a15543e7875316aa0b64000882b047e197c0018b410d9a00ec06782ad0dca00542be85c717420be42c085690aa62a34377851f0c6619ac0054029855200a4319818880532fec007845f1346089c53b80db03b2067c1e78409151a154c2b48271019e0ab437280150afa171c5d080110dc226ec020402790661fe4377851f0c6619ac176856f0452009c15882b906120a1c001402790721b0c415872b013e028403d402580360004139882d10620c6c1e880dd017602e420982cd03ca0f1c3fd823d04ae20cc28f87cf0cfd008e0d281a302110086000869f0c21006e41a801b105a00041398065066600bc0f7814b0b9e20bc1a4834b01120e5c237813f05e203e403b81870099007e41586230862201c1fa82d4803720b441c80010546034200bc001105602dc25b822e801b00041f8834906960032007c835003e005c0db801b000209b4415880f001e02dc056806f096612d441c82e505c20b8c416800d0666056c1a580d9004e04f411280f0801f203c000826d002e007c010882d066620e4385882b091206dc00d806b0fe6048405c80bb0826008c17282e1027a003c05a4023800209b400b801f0042008c418882d101e20ac24488390e16006c19981b70fe6048405c80bb08260264050809f040e20cc4048807101a1ea43d78621061208dc1f4823f07ea000c0f8825704c2071a011c80f0002005c0db801b00ce0d241a582a71059008640781b70036061425e401f906a006c00b801f0042008c0128831105a0ccc40488071056188404d80010f661ea43d887af0f4a20e42478379036e09b403587f306fa00c42dd807d02d202bc419832501b20c2405c80bb05ca0b8434f841305e206bc1b980b5047e118c2d7820102321e4c23b83ff02d9009600d8017004600040db806706920d2c153882c8047203c41a402180021e9400f82f510710036000826d037603d434f800c803f20d4000801b101e03444164017836e0004415882f0f621ecc0128017036e006c00f880f1069007e0c284bc802f20e400f8835005e20c40118021096612d400b85ba804320b441a8839105e00040178831003620ac31584890046008409c882b057a092a012c0010f661e94415882f0c560094000801b0052203c41a402981a220b2012c839106a00bc41881b905e90086000826d10560b941688431021d007e40788348037094c41d40098442002200cc7530419005614682a50029005e41787f30ce21ef4073805e802b0a0c0db804880230bfc16c82f8801f08fc12d400b84520ac2003c8310a3e0004136819d05d90016418827b0add0006135800104ce20d2000c001101e20d2000c001106a20b40da8146800320d40da8839105a0ccc007805b106a20ac005804f000a152c0008073002a2d045aa845f101a2e2c16c8bbd044e29dc06d825d173a001c6058011147a029c0cf80eb09ba005c1138a7701b6029c0cf8ab7079d005e366803b03f100563a9882b02ca1adc10b81d702ed00464048036800f00143de8835105620e4005854b0c46)) (q (ReplayFast.packedGroup 1 0x203c00080751059000600083f10006203441a40038002000c1a08273106a20ac00287cf000e20e400582e505c20b8c004838f02a220bc0e88623008e) (ReplayFast.packedGroup 0 0x41a8209106a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a0008040000000000040000000000000100840a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a0008040000000000040000000000000100840a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a0008040000000000040000000000000100840a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 91, 100, 158, 206, 215, 229, 231, 235, 251] 0x80008a0008040000000000040000000000000100840a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
