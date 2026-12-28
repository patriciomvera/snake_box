import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1742a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b45582d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x79072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0xe619c31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1662ac51883) (leaf 0x167ec829a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a472869)) (.fork (leaf 0x14224446889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x122894)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822c456891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x109145) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d2394718c5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc8589310)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21a433849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f478881)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x14622c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15229c52889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2744a893) (leaf 0x141852))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x124898)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10d197) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee19c2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2b44688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc4d82302)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0xee19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10ea1b)) (.fork (leaf 0x1422744d895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43685d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb4561234)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39853) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3945686d)) (.fork (leaf 0x13625449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842e821) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1a233c668cb)) (.fork (leaf 0x16e2d459893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x340380600a113826048020) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x121812)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4f01e)) (.fork (leaf 0x14227c4b88f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdb5af24a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x10615d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1cc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b44682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de3446788f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x104a07) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb255d2b8)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd1d9c336)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e22c456831) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xca58d240)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x85)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba56d236)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd95ab248)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12781e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x180efa2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10a16d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e821) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c6584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422744681d) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x2022043c841) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb6565234)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x132834))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10d1ef)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd5da4246)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1131c7)) (.fork (leaf 0xe61ac33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63746d85b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1762d459893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0x1021c436869) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1141a1) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x12223c46889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xce595242)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61b43584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x13e25c4781f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11e23445883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbf57723a)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfa1742681d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1cc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17a2d44e895)) (.fork (leaf 0x15a2ac4682d) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15626c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31843) (leaf 0x129822))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6985b)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb155b2b4)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239454869)) (.fork (leaf 0x1a224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd159b244)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114621440))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e22c456891) (leaf 0x184f02602))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c48821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da394718a5)) (.fork (leaf 0x13e2444788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120890)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a23344684d)) (.fork (leaf 0x1d21c434867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c460881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14624c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb956b236)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a25449815) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x18620c21803)) (.fork (leaf 0x1822844f89d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11f88e)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2844e895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3345686d)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd4da2246)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e31c61847)) (.fork (leaf 0x1021842c821) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf61cc3583b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1be36c678cb)) (.fork (leaf 0x16e2d459833) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xee15c1b817)) (.fork (leaf 0x10e1a1) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11318f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcd593242)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61b435863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5702e)) (.fork (leaf 0x17e2844f81f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11d80a)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xf61cc35863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdbdb035e)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b9)) (.fork (leaf 0xc217c2d857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc3d802fe)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c23827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021f43d875) (leaf 0x138840))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb355f2bc)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635469853)) (.fork (leaf 0x1e61ec3b873) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da394668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd2d9e33a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842f851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da394668c5)) (.fork (leaf 0x10e1b1) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2540e815)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcb58f240)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbc5712e0)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1b23542c855)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12581a)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e434859) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x103145) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f899) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc758730c)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a23346284d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc78881)) (.fork (leaf 0x13a2544681d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x20220430841) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1181ef)) (.fork (leaf 0x16a2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232463889)) (.fork (leaf 0xd619c31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233448851)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c629451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a472869)) (.fork (leaf 0x16224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcf597242)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x73066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc05792f0)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x10d1ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12681c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee35c698c7)) (.fork (leaf 0xee1cc33857) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6384f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232462889)) (.fork (leaf 0xe619c31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762dc59893) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x1c62ac51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x16224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd0d9a244)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822c456831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d2394718a5)) (.fork (leaf 0x10f18d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x120810)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e478881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb8d6a236)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11f80e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1b63346588b)) (.fork (leaf 0xce18c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x110a1f)) (.fork (leaf 0x17a2744d895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021f43683d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4d62234)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16b6cf29c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1a625449883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x13e25c0f817)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11218f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121892)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5602c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbdd742e6)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10114b) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22e454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdbdb024a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0x10815d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2b44682d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc357f2fc)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e334658c3)) (.fork (leaf 0xee1a433827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x10c17b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1e62ec598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd259d338)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba354668c5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1540e815)) (.fork (leaf 0x1422744c821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4780f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcad8e240)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21e434867) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10ea1b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbbd702de)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722a452889) (leaf 0x1726dd2a0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd9dac248)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a839) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10c16d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x102145) (leaf 0x15222414809)) (.fork (leaf 0x1822844f899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x15a2744680d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc758723e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x20220438841) (leaf 0x139842))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd5da4346)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0xd619c31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436831) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15629451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14224447889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xced96242)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3184b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbfd782ee)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023f44087d)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdcdb224a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2b45582d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3446784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31823) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x102a03) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15a29416825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd1d9c244)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622b448831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea394718c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc9d8c240)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346288d)) (.fork (leaf 0xf21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18624c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2744c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd8daa248)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc658523e)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c6588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422744a81d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5d64234)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20230440841)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1f61ec3986b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x107151) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1762d4598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1101a1) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11718f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcdd94242)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5a034)) (.fork (leaf 0x13e26c4b88f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x1766e55c8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10e195) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b124a)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17d6f32a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc4581300)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0xee1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f43d85d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11a804)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3946686d)) (.fork (leaf 0x12e25449883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x123816)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842e851) (leaf 0x128820))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcbd9031e)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xba15422815) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2744a815) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12589a)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e434839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b454831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x105145) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc7d8830e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1111a7) (leaf 0x16eed629e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2744a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124818)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 54 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a232462889)) (.fork (leaf 0x1c61ac33863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1e62d459893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c434831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x122814)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7506a)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622b45588d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90c5ec447384d21164229826288b310b45eb4453977e29dc5e08308889735ec53e82b71af1112618a81af10aa253a222ca77143e10ce36a8756885f29d40f0804f060510b65e7809d17a10abe15782e5051d10ae411887a885325cc4b88a8c883f0fc44f284ea88231e3c3c682e8881f1d7453b440d87ea1e8c192440991da29ea202c75514ed0fd63d287a905d10fce1d280bf07550fc65168a7687db1a4c0e4405d80ba29d21f3c447088a06aa166c8b7117a072206eca7b1052258c4648a1d07c1036610580dd01b20b321f0c8ef14f50f3e494892d03910f264ab8b1712b10f0653f848915be120a1d0c45f1596116218ac8df06290e7e42881ae873732e46674397930e256a1c7c5ff0f090e36581868c827f04fc538438b94fe10e4252835c871323dc53d437794fe0dd621c8371894e0d721afc6cb0d890d762408a7e86b33b9c10c8ee886af29c4557813a813b02743068a70869f37bc701434d9cc60854732419b9e22066a1a4c43909c10cc61988f1c83370cc478d4179833605e2198cf1504363c5a196c789164e1e02194c62b064f261c4a9432591462294546417982f206ba191c829143a26ba18dc45b15b6117218cc8d51302256218ac8dd035d0c3e0e482e91062226a184c5f114f50b5616f82d48607074c53a42fd8f420ba645388a103910b8e21c82e18a0a138216bc913122a072216ac2d903550b4628285070f090b2e2f885ed14de041c164c145028e071a163c50909c10b061a9835103550afe79d8f4a848309046b342bd8482359215dc2411ac50ae61208d60855309046af422d845a31f2152c22d18f50a8e1168c78854308b463b429f845a31d2118c23118dd0a661188c6c850f08c46354285846231a2141c23118cd08d611a8c50850308d4627427d846a313213dc235189509be11a8c4884db046c620426b848a2fa2134c24517cd099e1228be484cb09145f14263846e2f1a11ec23d176d097611e8bb4847f08fc5d44249847e2e9a119cb99049208cc5c5425b84922e1a129ca6d0b59094653485a0849f254459a8954849b23544c0894e848f04ec53842419ab607fc6ae423b83a229d211cca71026e00b409e4235988a07e4623423198c631940c7ca75031e29f2117cc53158e3152116cc71041231ca115c63914f1048e6188c2f18062b0c602410f9832043c60d411b823630ac60c8c1b0452046c12182451856048c5ec8be917f6046c12282371856048c6168c111826300c6028bf717ce09345eb422997da2afc5f74123983630645e78ab317a1046e127811b048a2fac1218bdd04822f3411e8bbd024608b41178231046a08ac1148f491e8e2d32114c22916b508ae1158b68846b08e45b94231846a2e02117c231172108b61168ba0824708ec5d7411b848a090c11b823d047e2ffc6008bed17de2fa45ec8bdb179e2f445e48bb71752048c119822f17122e2c5c28b7902362dda091cb9917262e540918246849f09141218237182a305c6018c0504962fec5f48bdb049b2f1c5df8aad1781092e6028c0317da2aec5f7424984922dd40e58b76849308bc5bc42478cee29c2122cbdf04062f82121c23704822f2a11bc243048a08dc119822f17362e745ca8b8917162e145bc811716ed091611f8baa848708f45dc4241848208fc11d8bac848308f45dd423f974608045d2423d976207dc5d9423b845a08dc5cf422d846208b45c74231846a08c45bf4235847208d45b84239847208ec7a38f45169508ee1148b58847308ac5b34237845a08cc5c6422d846208b45be4231846a08c45b74235846a08dc7a28f43169108de1148b56846b08ac5b24233845a08bc5bd422d846208b45b64231846208cc7a18f41168d08ce1148b54846308ac5b1422f845a2dac11782311e7e3cf45a1423184522d42117c22b16bd08b6116822f1e823cfc5a2422f84522d4a116cb61045729ac5ae422994ce2d3a113c00915fa002a10ec00915f6002a10dc00915f2002a10cc00915ee002a10ac00915de002a109c00915ae002a105c005153a001a104c0051536001a101c0051532001a100c005152e001a0ffc001152a000a0fcc0011526000a0fbc0011522000a0e5c001151e000a0e4ca6d14d22a220e3ca6b14ce2a1a0d7ca6914da2a120d5ca6714d62a0a0d0c9df0015067e4238006833b2114003419b902e000a0cbc81500050656379800682fb1bb4003417b8dce001a0bcc6bd000505c630f800682db1874003416b8c32001a0b0c613000d05662e9800282af172400341558b8e001a0a9c5c5000d050e2e180068267170400341318b76001a090c5b9000d04762be8002823715ec00141178af2000a08ac0070aee0012089c0070aea0012088c0070ae60012086c0070ade0012084c0030ac60002070c0030ac2000206fc0030abe000206ec5210011036628f800881af147400440d58a360022069c4bd0011033e2198008819710bc00440c985960012063c2c10009030e15f8004817f0af400240b985720012058c287000102b614280008157067c00240a5833a0012051c19b0009027e0cb8004811b05ac00040838162001203ec0ad000901ee055800480f30294002407581460012037c09f000901a603c800080cb01d4000406380d20012016c0650009006e002801b000d005600080150005004600080110005003e000800f0005) (q (ReplayFast.packedGroup 6 0x324a25bca530b610cde25b8336847b08f431945f1847a097660f825d0be230da23dc23d05070a0c23d8c208c4717a4311461d8c3a188a354cea91d751a9e7548eb88d2f3a9c75c46959cfe3a42349ce410bb51a3670c8e2e8d17385c71746899c2e38b2342cdef1c0919de6e38ddc8cdf37246ee465f9b8e377a32acdc91bbd194e2508db2848334ac12046519a5a0902323cd011a29190e67f8d148c77340468b410b8216331a31cc10b198918ce60f8282847b18bc11e8bf48c5f2fc460542bf9e420afa316cf1f057d189e78f8f26847f08fc65744bd847e32b2085c23f021632c2143c287192908fe31384cf054a0a6425e823f18bd189e1438c988c4b0a1c64b42bf9e460afa198cf130661188e77e847e8c3f3be429c45e99d9a17a230ececb0bd1178676385e48bb7394c2f045d99ca2176a28ece4f0a3a126472e451d869a39aa250cd770bb112766ba84a088a735cc229449b9ade0af2225c2a9093612746b6844b1af9127624e8d8a8937126c6cc42419a7a090215dcd3b05750ae669c82b8893f34d415042a98c320aa424f8d330a3a350a24fc49f1aa1186668e86139a0e181e678860199ba17f666685f9996e17ce651829f84de323a141cc3504b909be2f885f3053e0a0c62b8c3304dd17ce63f8c808be3307423dcbf1180d096e5c2825a88ef2e0c12d42bf857e11dc23d8f3088ef11dc79c42bf857e17c423d8f2e8be311dc79b45e98bd23b9424b8ed88bd30d6477845e58bca3b8c24b8ed68bcb0d6477745e18bc2126473045e1869a39ba2edc5db0932397a2edc34d1cd917662ec85db089636122edc49d1b25176624d8da0894312842ec844b1b05176624e8d908943126c6cf445388a612842258d80894312746c744538936367215ec2bd08a6112c6bf4453893a363215ec49b1b35090612082bd0a3a352a15ec49f1ab10aee15e82bb0a3a352215dc49f1aad0ae615d82b90a3a351a15cc49f1aa90a8615c82a10a3a3512150c49f1aa50a1e13d82a3097a0a1662d828684f731fc642425d84ba0a84142827b18b1097663f8c8284b70994216845304930974124825b0941175e36c8a76887f10fc53e45d59db612a476e45d393221094538417383f2061c0b9451594fa140c28a42af83fe0aba2e8c1f7016a025403f435f83f20d7a240c48114fd173e1d78ab1075117264a88b1512b1171e53b875f16121d721abc357027d02ce10180b28b8b115453e45c38eb629da2e0c75914ed16ee0ff88188207040c53745b98cc629ba2d6c7d114f116ae3e68a788b4b23d453d45a191e229ea147c1ff051d166e4798a7a8b2707e40b9458d83ee01fa2c5c0ff14dd04060808a6e820b0414537402f839600ba2c4c1d514e9117e22f8a7c8b0f117453e41c3838629ca0dec1bd14e501c61008070837f06fc5394585891229fa241c48314fd15fe2438a7e890b121453f457d83f21b122bdc70d14e515e638a8a728aef1c3c5394575843a295a2b9c7d314f115c63ab8a768adf04e45384137826e29c22b5c68914e115960fb85d88ac71a3453845618d0629c22afc68514e1155e3ea8a788a9b1f3c53c44678f9629e2113c2270aad11862308467151512fe3c6832c809301242cf8a72897b09f425f8c39187630c461781230a9a12fc61c8123185e30c461d86991836307c60484bd0ab32fb41158bee8a9b29bc0a68a711832307c60484bd0a6b2fb43248bee897f14d425f8c1b1832153425f8c190ab214d42a584bd18162fc4132842d08a6157612e82490942096c5c18aa31709156625f8c190a6a29bc6028c090a9612f22a6cc03181208a425e454b97da02f45f741bb837629ca2a2c9670c6e093a2a1c2e505d606aa2a0c94f1666255209ec13d14e114f653780bb0296040229dca7f09122b8424344a189422e5a25fc4bf184511fe23f8f088a7311fc7834535897e3092229c453178510b62168bd28a6329dc2f5852994ee1e3c3ad45219a061e4c682451f9c36245c70e451d9a8211d469f451b9a22340c56a8d048a33372c4548dcc8a2f29bc07f8ab701f912a62548a7c8a2b0ad422f405d80ba16ac538450f894e1202215c2e908560722283c1d714e912062448add09011376256848a88eb29e423a827914e911d64028a7088e7182c34142458396161a121ca770ebe2c743ad42378d9a1d5a08dc8cb118e06ba087c9531672253a085c4dd09be08b4118823f18c208d423a847301b7046c11b8243048a31046178c4317da092c0858bef17da30c46178bbf1782036c3288a6e82172f1c5ed810f17de2fb46188c2f179e2f44085866f14e1043e5f48bd717ce2ff4608810f184d11ce23984fd97ee09b40918c0c88eb09b4091847509f73044614811b1885137e63f8c8889bb327464d84dd045f322c1178c8c89bb08fc268cc5d05320a94267cc7f190d08fe14084cf097e30a411f84751825133e61f84bf0983308c60c8c1b187a30c45628c2e897f08fc6078c0d049612f611e8bf2847f08f42398bf8847b099c25784bd046708f411f84a1046512f62298bc4895f10b45ea44a1894229c45c985ab172912865c9805d1729127e6a682131a9d12766c3820b1b11126e6ca88591b2d126624c8a711cae109472a44999caa264472b44979da2273c767447f9e060fc4780447b9e56087479644779e66089c79a447588e609ae5fe826b085a) (ReplayFast.packedGroup 6 0x230453b437186e229fa37ec8d90df900ee16f803a949b0154526499d91ba26722cdc59b14f529963d18a7894c31cdc36486f70af9296631286c084571cc41154a559c7a24fa514ca290ae91cce39989ee880b29dc20285708457178c50740bd817a08ac5374a5394e204f4552813e928f251c34a4a4d816e2312523ce25147f245c71c8942937b26f475649079d023a2475286a90c3a0cc4473819b0c3e241c2f04a399462093c4b18a7a946b372c5718dcc9463233453d4a2f934628b6429839e9433293c53c46318c62177c3988a0e880b2c842024a1399de148467b8d0c91ef29cc2cc88f692ff29bc602897e9423171406185868da31b444d74a0f91ae18242b244618292052c23082c88a37344c28d8cef19ed23c646488f08ed710ec3b547a79a061e9c6824a0d88e20c0a505c0970b1928267148eb51c7a3a8c49f8a018f563a324ffca7d094e17124feca7d094e161a236c46d14f927ee326864b035d27d609b8ab70add27ce53c864d13c927c63a289ef946e28524f2c10901be279453c49d193a214cc53d88c914f2293c4f4c963049d279e04d8a7093cb1f743cd85aa93c708041e281c693a3271426a84cd14f219340fc864b035e1c2c4e889df94fa27560c48a7493a329ec41088c90b8a243442a85ba939306242e249c594ea26ce2538a7c935709344c08857089126764cb899c935329d42c48aa50a0d269632783e10b41268e31b896b12a12676428876c87c318dc32283e114dd266e2eb81be8c931f743f181bc817b02f43248a70932714646ea419d90f61ed40ce81c893231a441f6498b8292052c54549898192071a4bfc23d08f625ce4678c1892e3261c322894e87ab25b42e983d512b1259610481c8904715cc58b85568fa711dc75286a9120e1f4a40cc477104621a46ed8ded1baa2062143c5d5194229d45398c8d108a0a1c4aacca91979252e23b87d2928f208c349494390461472312c5d50c49126e41c849a88a720e4229449d90721272329c8390ca512f62ea84bc857b1754143423f8baa08fa12dc25b0baa20e415e45b184b617542d846b18baa096c358447b8baa096c23d423d8baa096c11e461d88ee1872311c4770c45178623b85e08d2b21a434a493f90461762497c8230bb7390c2ed491790d239ea3d5c8691cf91e9e3d587a70391244e53b872f121f1e3c121490d856e29f22d0c105153e040a2cdc5a11656166a184c30914ed242e6188699185d241e75b8e971d3d23de3f5857691eb3aac4688eac8d6f096c2ea8ca10d6d23ce4c0895a91e3258c4a848ef94fe12542bf48ed8662187c0cd88e691cb1cd453b463988de29f2085c5d50c7223b464f88eb11ca042a476c4bd021523ae4228c8a90d329fc738843f1ce5175662985d718a911de2ea8a7e84b7096c4348a6f0b3a11da473cf29057d2396143823e91c718fc302856491c329f415a84a50b8923464e289c30391233e618814d185d231e412887b033e26b2415c9631055231601c802e918715ac09885608f8b17fc3e248c1916e2c143ba48bd94e21a442ff856a8eeb29dc3c68774916f29dc3c686d3081d1a7634e869b151922be2e28587055a02ac0e3481785d2205a40ccdeb1c02384c40c48ad85d20724412887a912302340e1488f8bd610aa40ac81510f5223665981f31969221e650861890d729dc3c785eb0be329dc2e08b190b850e3e1748411071d08f611e81230be121a623b804904b52176659871f1969212e75589c51d59211e08180630b15211665981e519690f2e70d83cb1c39210666d8ce287c3051c538416b82d61e221e7ce1b079e38720b5c16b02c2166a0b8c38902e20f82415c82b0f6920e66b4882d1ad520de0ff81aa9047391438a8e4690331a3437d87e98d2638f434a85d90fd11ff63c587fc902f07242158823102b2c0443c48118612201e2f6858a8ffb1e4454647f7826604842af47f585d20724418889c8fe715dc0a185788fd31a5c73e87d31d1a1f567518eb48fa718742f083310c3e189c0cd862c8f9f1e3c0e447c990ea2cac43b47c78bc615923e2c78f0f091f0e2f588f88f83177c2b247bf935e05f44db47bd832a05ec3c347bb90521ed6439815310f51ece53d882914560f823d7c599139a21ca379ca7b0bd61bca108c57102da103a107c20f042208ea0aac1550af51ea610382050e1d1e9636989c513591e8e2338b1f0b591e862ff86910d1d1e7e20c80bb07dd1e6e37c86f7035d09162c882448efb29ec2f18a2b0de50d7e37b835e8de729ec41486f28ef726dc4da88250da607223bbc41105d21dd636985c08edb207c2dd476b85660a3a3b2c50909c21d6e103820503551d56221844103551d260ee81e1038d0e861d08a7c807700ec017471592ee29ea387c2ed05de06aa385c997133206ba37ec997106616ea37dce2b1c1e37c46fd46f394f6258c1f046ed9bee3842374cdf71c151b9e6e88de6857b0af46dd449f9b4e36ea24dc49f09351b666848d1e8d8b337c67946c399be33e235bc6b7199d1b066488caa8b6316c465246199922329215ec6bd0c320aa615e82a91ae11af62258da88c331af4150c2a10c3234da35ec6bd0c27184c69046bd8d7a181e3038d0a8d7b1af4300c60119e91af635e85fd8bfa338235ec6b70bf317e466846b78d6217ce2f98cba8d6316c414fc29f194d16c623d826f84de))) (q (ReplayFast.packedGroup 6 0x31c18e4b5594e210845aa4b6599b2338c5b28a76962716ac5898572978f1f7c31b85aa977b08f423d8bbb98362ddc6024baf821a1b4c5d04b3794de25d45d746b194de30143584adf966e2b7a5dccdd916392ede11e847b176b306c1948c049767273c24a8bb1905221ca5d7c63502352d1e6db8519168d2eb616d8b5297570f3c7124ba999c6284a5b9c5ff0f110e262298e0f0d2e2dca0b8c171033a0e221cbc645072d25fe16d897e96132a146e145d1840e17423e1c9150f8527c65258a1d109a20a437e89f113322c22586cb0d0f112e9e4e78495136e26bc0be819c969b18ac5a64ba58e5e2c542e34b658d862d925d1c8b70eea1fbc184851685c7081c1714b7f94e202d45bf4ba18e5e2c543b04b9f968a18b25cecdab1737284c5af4b9998621a7c61749e394ee1cdc3ef89e2972f08f430c4b959bb22e2a5c9c34b17252dce5a48e2516e63ad25c9c50309c12e464c08ab296ff025c09f4b0993f62dfa563c90d074116964b18ac716121692494c011001e24a22b1c56314e11276328849c95a32b4424e4b8f95a2194a5a2c3310c4d2c7658e8b44971b2c747004b8b963a37fa25ec4bd165508fe11f8b2a971332fc59445138a2629f22cdc59b14f52d665ac8a7a8c6b18d45374b07960e29f24d2c637134a29ba5bbcb7714f1238e46588e2970f1ecc53d431b863629f25c0c03f028e0784027807096ff258c47943f594e2262c1fa8a8a96fb0b241234b7b9a322d7a5bcc6970fa92d065a086c2850f0a1c5944a95952a2ca25bbc6290ffe26425b2c5211a1925762108b64925b25744bd89588b3717ac496859a96eb051c0f0807096ab2d54538406580ca162a5abc1df16ad094e02e825296e73a8c3f88a0096d732345398a75194221145b54b3993262ce25b8cdbf16dd291e6938ad293231cbc3ef85ac928f32f4594461d9d02381c709868d128e37ec37d8e0f14aa3a0430e8a011d563ab4425890708de26445234b6586a62d92471c5e311c52dbe6ea8b3896db258c4fd824e96d718645a04b698ba60f7c1e44b678092011c43948e38e62238a5b2c09707492d2e4ba8b4a96c72d046724b6196821b121e2ce1b1c3a0f2c1e245638bfe158a1e2c92d07892d7e69182b893130ebc473898896bb13dc06b83ae8fab1f545a44b4b85d22d2a5adc59510e92d664148a1d02e11dae7558b0b1d590d461a8876a96af09540de45a38122294a01dc055016e00ea1fac261048d0bf61fa82fc896f12dc2d142af855e06aa5aac09b13e905ae3c7816a968f127c5a3443394ee28ac2194b5386960fe43cf42c786960b1a5a8c82908112d3e53b8a2b0daa10125a6c98712ad278e2f68a2b046d1ece2f687b29323386c70e83cb13c60f3a2b1c113022226442b18b0311792d2e3e4859508552ad610181c884b7096c5a346358c6a163c2dc42af85820aba30fc61f03351876578861c952f2bc45438ab50fa51a963528af1152d241e578890690331a9457888188d6f2bac57486b696932bc44a54b478d4a1b9a5a2c6a50d092d0e352834e84b72ba4575825a8b632ba42d8423d95d208f25a0caeb0735042e575810b167b335c676433195e20cc20cdcaf103352ce63528dea96572bac66a4b2995d6334a58ec6a51bd91ece4ba87b2871b0e342b5440d931a169c3fa42fd881a0bf41924b198c5226443364b158f1a1f3a476caf10c4623b2585cab904062342583c51115592bf63668a9095f7261c5594af9815602940e14af790522b1a51aca351b6d2bc653e8f0b0a263c32577ccfd0a352bae66488e5199525fe53f849509051b6636c849a8d632ba45388c1b119e1ac223dcae908f625fa574cbed17de02f22e4c96302361722571c9431b852b7e53d89750bda102256ec7370e7206ba23dc47b047a2b5e4858c1a958f29ec4b1838893931254242492994fa1d5415a89c8878b0f144948ac695ab0ae46868d2287b702f44b683db049d0ae655182b8952f2a8c31d8cfd048234443298d270cee0aec1a789430d12370c4a38dd90d2e37b454b894a89372a8c24d4ad395460aea328caa30ca12b46551824084b72a8c12d4acf8c5625ac4ad4ac792ca071a3bcc7710ef215aa562ca7d056a145404f85c49587164c16084e4958329fc21c857e957f063c4ff8a7491cf0ebc03c83a48c3b37ec70a868d128e1a5c30e833111ce066c30f85e11d6a3a8c5008a550a3f38a437d851f1c0d2106688851b0a42210255eca770822171a55dc2e90856165c3e44ab988da18e40e3443f887e29fa55bccb30e4e32d255ace811d112ace4b18aaf909a0f224d5ca4b01c2037c32689aa955b29f40c689fe9553372c1668dcc954734c43f78d2e847f08fc550cca119511a966f18de114611a7e34f86a503912a7630588c29537078c0ef8a8a953329c420c8238952f37fc75a8e131d4638a452a8a00952b323452c8a9394e632f465f8845193e1862323ce251c4e147c70386e88c77191c31d8d031a0a33ec56a8cee9523287c4d74a8f92c623244ad4a898a9a2862497c0bd0b551dde3bb8a7688a724bc34a42b98572114a25ec4bd198108fe11f8cc2950f1eac747493f927e12867108e3a893b127441c84a11b692a1624e8db0928712746d7493f9286245a3f8ce3f127d1fbe3f78a770fe2096453747ef94e61fbc53b48af915e29f2541c43d14f92a064118a789183) (q (ReplayFast.packedGroup 6 0x129421c85148693140c1a44bef8b222dfa5f6ca710c16260c3ff86450ad52ad642e8ab50b912ea653b8cd917512fae472873b05c10f064e783c097c321641bb4bd7939e2d1a5d8ca770bce244a5d7c96317612e8e06384dd14e52e66539879b0aed2d6653f84a708721612547c987151d2c3616d897e8223044c08888cf173229c257dc5990fca19b225ec4bd196608fc15e8acd991a322c5668cb484a329bc024825095ef23045d14a99822a2eba4f8cafb14fd22364468a7c939305ec5f0447388e629c24bfc9c914fd137616984dc908f25fc53f42cd859a29fa3b2cb0d0f0d028e53f8a7905de0bb41f483e301460e5e3b28bde81bb1fbc3ef884681471ea442c83eb07c60f7453a80dd14f6292c4648963072e29c404d827114a62a6446481870a12087c03e8a8302e6028c0e389f107e503761f183eb0e1e02642c6830901b92a66538809b1531107e289841e957f29e450ec79b179127464e88a7693d329cc36488f693a3179c29447638c8a261c087473394fe111c240440797ba29da065c0cb14e2101c368ca790a662864182c84d12e1032e53a8407019629cc53c8533143229ec18289e9109a192c53d8963143a273457b8b590da1166e2e9898107550c1653c80cb14e60c14184840b845629da182ca19060a14cc53d840713d10c1653c830506bf1cec53b43058a66136c26c8a7b15ea032c5398a79017a282c50c830514de00ec26689d103560b541af835114f90d7e0ff80ad13f62afc4cc835e880f29e4065835794e6237446f879b13da281c5018a1914ee27cc3ee831515021b2453083378ec6103a065c0cb14ed0cd60c68271043d0c164648544859b12b416988ee84571cec3ee84448197166c26c84cd14f214cc57a8a1914ea29ec464854514de032c4b1824f017a19145388a4d109a2e445b485a313a208660b58a7d0356129c04b89a914a60fcc18240cb943214cc53d8859019602f447840cb8a6629ec4648a790196174c55940cb819628642998a7b119229e442c897114e211f423c854514de288453a84d9099a2bd42d1821913561ccc115870a843329f45378a7514f21cec0b589a9030a2fac01f842f08ea086432485ac843329bc01f89a506122e9a065ca190a6629ec4648a7910b225c4496847d0a8a29bc53a84d9099a149457a896d07b60f5418c824f0b46032c0b5c1dd03c22f5c3a440cb94ea168c53889a917da29c44d4818f10b223244b683c9130a288453a873b0402006c1f0803f085e013c038835714a611d418882f5019605ac04e8789097e101c166842b08160cdc19a821917d12fb65f5818514f92fae53a81c717af29f41568bd697d3272c3fe4ba78e7619242b884451335166e2cd8a7a8b4b273c2bf459b89b2033c0568b5d099a29e42998a19016207fc4b188c917ce191453885cf105a29dc2d28a210b3627ec4268a7514fa129c4cc8ba715812f9e4b188c9049d2d7653c853308652bee25388ee819f14cc46484d9099a29e4292852b15ea28642a28a6f12c610cc57d884d049e29c45b480bd14fa2f9c1a882b3007e0f8423e845f0b9e2d7453a81e1009e01c406780d307e92f9e26c84cd15ea29f41a882b308fa171422f809f13112a3e4268a8e9577213455d4be580f601bc1d54b7d8c4a29d46508ca916f92f666718cfd10812f5e4c483a096af2d5c5394bd594fa0acc21d8b0697973ad430fc5e10c3d2d1e53f84a7087214ea2d1ca71028a168a2d8ca711836233c2d848cb94962db2311cda3168d187e31188ed0c3e293c5cf477d94f6232c3be488d887227fa2e4ccb3196a29d444685c89513140c15a895d0a85031e53b80c705a6258c42c87dd0daa28ac5444b7f939a2ec2506c50509c920865168ace886722fc5c840c794ee1cbc5068a7714561b543ee84330bc61e6c41080c7087e2f32063c0c717ca29dc3ee84330bda29bc2568a0d06ba14ac29285e314561e6c41086d514e21bdc1088bd5007629f4538805b095a108428a8ac512520abc2308b7e941b2f7c4e68a770e5e29dc3ee8a2b0daa08445f28a7100b62f642568829135a15cc5eb8a0d0fe62f2a506c4750afe06c45064be594ee2f6432287ff0e5e29925f1c277044d2f860ca8b0d0f792f665ec8bdf887229f25eec5e308652f6e2f58ba097b329dc3ee8a4f0daa28ac5d2885905a6258c544c9cd0f762a225d2c4ad06b92a264638ba48da320a450e8bb1033a164438586d090571b3c5d247c78bda10ca33dca7d031a27f22e4c1eb038d0c160c282c8818f031c42c82d312c629dc3ee8a2b0daa2734463882b1749031e2e48a710842016c5eb8af514ee20b42568a2b018e1bdc2bf8a7d056a0c74397886b060a2f52063ca770e5e1724538842100b62f5c57a8a4f14ee1f742568bc70ae624bc5378475158a031a2e4cbd70a66293c53b864515121be437b811b0b92150451687390f8e19ec5324a898c8a2f5c2998a4f14ee1f745898a890e6e1ce4516810f0b9219fc1224bd7871629f2115c64b04552f5653b8a2b12c61f743978b4f116e178c51682e910292df65be8bd391d6251a562ca7d0a062b125aaca7100b609c45aa4bd1863a2134454887a937b26f47554bcf945a1eba5e6c9cd135d2f2e468851497931f7456e85aa89bb125426e4b7d94b2221e4438b8888e71ffc23940c794e2031c5be492994fa140c49440c78172) (ReplayFast.packedGroup 6 0x239406e81118fba1b542e340dd94de1df44728a7f04a21ffc21c84a7109a2ff45ac84930b4e2d4c4e78baf009220a44b1887b1152140c581864518de037403ac05d0cf22dd43c4818f168208ec50888af023e04bc13b8135078e01d206ecc19151e33647038c0508f632846548845128e148451f8db706ee30f45d68c4714b233bc321849d0cbe14645dc8e811b46323454a8c451b562d846df8b6f171a384c3468df10df6114c66c8ef51d2e14646db852119de3afc6028a6f0a3e37ec7188e0f07d60f5c06e8d1904b61b6408886228ef338c43b188190c8f2914524877880eb2f9403a80b28c4723d4311864684b73a5c71287f114022a5c5bc893f156a096c374425184a21df453d8b73909a1b543ee88e512c629f44148b53157b2af440a489192c629fc5378a7310520d2c53e83770872140c3df83d705da05ac5b38065112206aa128ca7d16a62d643df8a7b022f29fc539884d12c620a408b8250947f2eb43d8cc47184d1de651587ff1d563ab44de88f5138214c43e283cf0d3a1ec43bc451f9d2e37ec28f8e0f147d0f3e3c78b7281bb1cbc51583cf078a1dd445b830901b92a7654e8a709747129c586c43918390f065d1884d07822eba3beca7d14fe29ec3be8963105221343df8c5d14ab2acc4428b5310f51efe4e78b588efb1efc53986d50fba04244e68a7f14f620a4515843917261df438589ae8f7f29ec4148a7f094e2c345ac89cf08720d7442c8a2b172623243be81170e16258c3df4117822e258c5d944b791a21dea128c7bb10e6094c25b8250947f29545008a9716f228fc4258baa968301740c7858893d32d0462948f792d629cc47b89e9103e2f3a61ecae3161230f46d14c7189fe10745f14b8b9b562edc5c54a098d2e28225a9ca7f16a531be5188957069531b6281843909d531ae53b872f0f26171a514c7e11451305653b8a2b048617c460a85c09413282430f4c6989fe13d454546478dda191c71587f108a622524f3c5d3130e26044f383f29823304453b4c67801e1d6c0b946478c8e29ea54ec7ff153931962998c5a983b125460e4b1d9772318c58e4b8b972a2e2c631ca351b7d31764648a310691316e53f8c578e1e0dda629ca770a422b5260ac7ef182931364a388eb04791ade5b088eb0d6d16962d28bd0878f26a462683c70e911cce53f84a70e65313653a89a9189a0ef41df874897fb2d6424089cf08222e5e414806992c621ea032c06900c908f611e8b89170f32845cb4adf94f620a45158adf170d2d6e3c78b5a9717376c5c54b8d9bb62e3258ecddb16392f2e6ec8b8c8cab2a1432a4bb7950a371225ec9430ca9042e25e810a847f08fc6734bad847e33a252cc23f02151ade35b86c48c4b1adc672447b88f6189211ec23d14b11f1e3e38a7696a32d4453d4b0d961a29fa1c6c38d14e10a1e53a828716fb29fc5278a7d16a710e42874287850e301423d8b7d1a320a1c602847b16a50a1e31b8d19050e2ddc60d823d16a7189411f8c570f8333a45688a47188d0a1e5d682870fbe2df411e8c190f8205645178b530e6f1cdc3408bfd0cea29fa5a9c54d0f3629fc0cb835b176d28be0ac87df0b5616b437b868114fe0d6c5fe47c196fa08f460c87df0f821ce639c8737145e29fc5e5853316a51f062d68c530cfb19f43e04c538fbe16ac2d68c5d10431bdc3408820975b306c62d46758a662eb21adc3f906b60b6c299879e82b31f7c39c81590b5a19d44b58afa977b346465084bd19de314c5de8ad116fa21064208a4698bb306462dc23d16f9316611e8624937f33bc29089be98af042c62acce90c7521066748cfb1081314e677810b18a3190c31d852119b6339a323c6ed0c8d2d465158b50951f19145258a8e989f29dc2f58b4e956b3aac75689c308da2ad4539884514e91efe3df8170989b29d454d89a8989729dc2e085710fc20bf258cc7df0bda2c62624c015001e00441f382c6983b0b6c299848a821329cc08480df139a16445cc489594022252166ca7f12fe2bd416642e18eb60b82337c98908bd195632a866f146a370a54acc1d183208f454a4c4799b22f6260ecc1d14f9311623d8618983b29dc54a8c4514ea307453f8377050e30da622ca191779307654a847b180a08f460d8c2d14e6307453a8a790fbe1ffc6208c43047a306c53a8a790ffe307423d8c050fbe31044c388e5109a25ac5a68a7f16b228c425389cf188a30d602e8679041e30d45ad8c330f0a1b4c20f840e988b08f460d87ff08f630143d08c33153229ea621ca7f092a2d6254cc7df0bda28ac54c4a95952a30865b58c209883239450c85ac987b0b6416f8ba896b71e342088b5a986f0bb41778ba8986b29dc4e8841f0f8930ce1748b5b96b622b2616ca7d087229fa5d4cb7b0eb62ea2615c11b1565309e5238d1898432d945bd4c1d847a11ec60bcc1b0c563012163c5330eb60b1a494ca7d096224a24dfccfb1a2126ee4dd89bf15192dc66db851916e101d603a808307552ad655b8ab492ff29fc25682d312fd30562eb81ba919b138453d88cd156530463ef8bb097fb25ac5fe48f794e61e6c4e686d511ed27a653986f713d1301e230846308d2262a563cac711352ede23d8bb7180325ac6024bcb90b20b6c4b848959d461a9c5e541a1912a068444d4bff943229e43228a6497fb28b44a94bfb94e226342394bf794fa)))) (q (q (ReplayFast.packedGroup 6 0x4740658a7d01aa05c646489631052213447883c90c96193438587bf15fa2e5c46588811339047653d811d151e035208eca7108321a9405d85a314fe29cc53e80cb022b20a42538bdf0a060d2c5eb8be112c61eec43d8b6711522e040858209030a10ac18d85eb15f21fbc489410b838e0ab433740cb94fe032c06aca7b14fa29fc06a810b022a2d4c3ee8a190a661d8c42a88570c8a2b7455f8bdc82171a945388a7f022a00ec53e810b02e210e406a87dd0e5e1b5408e87330581047608e82e082e329c408a810b013629f428180d50fba05c426b83350daa31aa0b8c0d514fe286439789f30d4a00ec085809b14fa10e428187dd02e21cbc21c87dd07e2131c19a879318d617c42eb86c90612178c0b981af0ba220da0b8ca0d0eb61b5408e411581aa29fc4268963021629f421c85030fba045208ec1ff04a1045636a8a2b16fe2734414867b118e165c3d28ba10bd6205a085ca7d022a2d4c08a852119de29fc06a8ef50d4a34646d182cb069638c453d8df112c628c40638ca11566042c59a89870c86306c5c78c59195231345d689bf148e28ac4e688290f763a5c379817111ea047475f8b9b0a3d0b2e53d8a7d022a29fc63683f10e5e035415ec7dd021a14c44e6828792c62aea08aca7b1a3229fc06a80d91836316450c8ca1195231345d689bf148e1cbc2998bbd1c6214846778a7d0fba3bd435280c71b6e3a5c6f88cd90f8e04346278ce3180a2aa45cd81150cee103436c8b431b5a2dc475f861c84a3171c20387690f36208a08ec85d15322d8c60285b0822b29c44678c1b0b621ada06cc72f0ffe2ffa06aca7b01aa29fc5398a7d022a08f206aca7b14fe29f421c8115094e120453f85250a561a945398a7d0a0610e408a8a710076047404d8271031a12540ce804716ae1cbc4f882d90eb6087c3c98c15061217b406a8353146213143f88ac30bae31ac3f786490a2e078c1fe82f505f60f6c54582cb055a036206ac03b05b21d6c292852b092a011c21c8a0d0ba2035416a8c670bae31ac3f786490a2e0ff454d411d94fe29cc53e8115023a29ec11ec4a7161a12540ce843913e221643b1411d9a32323415e8c1b047a2eb4539884514fe29f42538115161a12540ce811d16c62bbc52386a5050e2e6c32a852119de33645b086d91b5a2edc58e8e311dea3afc1668a7b1be211ea0ceca4f16b1047660d8b86822b29ec08a819d0b4a29fc53e8439109a04743df8503172e2ebc0a98987119a08fe4728bd50cf61d6c0e58250833b29f453f85a5023a05e61a58c4905c6319208aca7b0d4a29cc53e811d14e216943df8e8116aa323460d823d17c234644b18b970f7622a445087a717021dac1e28ebf06ee33646718e970a32323415e8bad1b6e368c52c8ef50229047653d811d02f2261c3228a7d14fe29cc2d287bf1d0234646d18c8d057a296467785210c862e3c6db85190cee2f843978ef50d4a381c4148963172e1ed475f837718de22a41a48e97152a33646d5823f16e236fc4df8a4715c62ee437d86230efa114c709838912c620a43da8a7316ce2e5c515872f14fe0f7417783eb07ae0674312c203182214c43f78890833b22b43bb819d116d0e26718877917020e220cec7ef102105e653d8a730b4a29f41bb8ebf023a1efc5f08a7112c61eec414887b1d2e1a944548b81078a1dac64682bd183608f45d68e810a3236dc2908da314b23bd468c8cd919c6045608a8df0823b29ec53f8a7d0b4a189453887ff0f7e10e4426872f0a06258c1e08a2b10521eec47188e117ee063c3d283cf02e223440ce84b7135a2d440bc8753023a208a312c7bf14f6108402d82b5094e258c4148bd11055169653d85a514fe14cc71885250a5628646d18a7d191a0af452c8a731dea1a9468c88191b6e14644138a711836233c11e8bad0c762e3c33b893f0c6e3014358862515de291c5718bb91be23afc23d8dab14e621144f3ccd913d111ee28c8b951b6e36fc23d493f813621340c6850314fe129c51c888f821e279c1e3859a903329fc4138b548b4b29fc2998a191dea29ec6f885a5104e306c68c8da3191a0af452c8cef0a42190c5c78db70a3219dc5a1823d175a26fc5238ae3172a38c4539884510322e6c6d58dbf1d7e11ea2d2ca7d14f629fc41382b514fe29ec4b18439094e29c402d842110521694415c9291511209e50c8533109a1d8a40cc23d16c62e1a3d9cb5b0485102641384088d4b1ecc53d41159c0e2bbc31d8a47093a19dc5a18ae3172a384c34581150d4a2dbc7188dbf01462e723d9ca6f0fbe17b44f18b370f651fc60d583e702ea05ca37dce070df6188c709477d9c0e1a2c7098df11715188e5e58c631719147e6db8dab1b7e12f45718b431d02381c28c881887133a041c4447b9d2e29f430e8b3887131dac23d41159c0e37ec37d8388821b1f740868115105511ee1e28a08881b36dc58485191729037653e8a7f094e03743be825b80ba083a128ca2b18561d8c4b18b9710521e943668a49111e312a06eca7d01ba2d4c1c5888b10b22d644e78b9714f5037653e80dd0efa29cc36a87dd14f604d61bb885914fe129c21c88e514562ff420740dd94f629f4515825114fe1ffc3be88e50872129c5ac8b53109a2ff44e78963105221ec44480dd023f182c45f876505a21f0c0c7840d0f4a27f206eca7f087221342538bfd0efa) (q (ReplayFast.packedGroup 6 0x9653c86f70e961f32011c0310dca085c53886e5006629cc0188a6f00c6008c01281cb006a04fc0a08a7910061f9453f8a790a6e14cc4b58637084a1f441cf89528e1b261c1ce439f8e861d041cf46fb91ba21444a846e1894a1b82379ca790ffe1d143e846f18fca1f32377c923123a07220eacac903a91bae3ce8a8c8dcb009c53a862b86ee29f21aac355069618ac1ba46e1856a0c72306c96b0c191b7653a81d915960c0a35fca7309761b743c346a392d61a8a1ddc16108a61a3a1bac84d12ad09e670d83bb1c3904ee0a08a70806b29fc53a8035006629cc0188a6f00c6008c01283750a6e14cc53c896b0c6e21343f2832914e204ec13c87d10e5e29da1bac02714ea29f41ba44e995ce13a2351c62b109a255c59f83288cc329e431b8a4b0fa1183631b83a394960e764268952806b1afc01a8031042f29bc53f85330a6e1a8a01bc007033e21c201aca7f006229bc01a839d12d60e8c53a86610d7e18340198a7300d600dc01182010dc2273435b88250dca072453e84a70872075418184e1031e085c53b88090e6a1e343c446e58bce29da370c03314e627343708023006200d433086bf006601ac01b8a7914de25ac53a860d14e608043f28629100a19942298a7d094e07540c78217065a1b7435b86e3904a0722370c02314ea01ac18189b28dbb143c26b870c897712ec53946618d7e00cc0188a6f006e29cc4b586610fd629da35fcab114e11aee53a84ad06051ade4398b3110e11ac648f8a8c897712e425d870c8d4b25ac19446a392d62134194469b91b61a6a330c66114dd1a8642683188d3723640d741d983b229d2331c47309ae0722330c663161e1982337ca6f0fca196a335ca730e1a21d428782e88ccf207c43945238436148a32dca6f12d618dc331462394ea0634253823a8c4328dc3bf461d831a115230dc3b9076a071a30bca431436274c52b46158b2e229c43b45f58cce29ba2f8c66b14dd17be27082c089e713cc3ab40ff810a03fa2e5c347068a06aa190c31f0642071a2e3ca6d0db916fe53485f4852f299c14b405f94d6017a2dec6a10b631a8c54645a58f161e343c78791039222e445d8a8c8b07021403f4581977e2f04005c5ef14ed00260058a63001115b60058a5f001115a60058a5d0011159e52d800a8ac7278400540079086001a2adc83f000d154e41e80068aa320ec003454f901e002a29ec80d0015147e37880068a1f1bbc00344d78dd6001a262c6e5000d12ee371800689731b8400340038d7e000a23dc6bb000511ce310800688a7186c00344358c2e001a218c615000d10a62e58006881b16fc00344098b7a001a203c58300050ff62c08002800b001c2b680048003000c2b48000871f000c2b38000871b00242ad800a86a7154c00443358aa20022171c54f00110b2e25d8008858b12e400442c3886a0022146c43100110a2e162800485130b0c002427f851a00020ccc28b0001064e1448000832309fc004416f833200120b4c1930009044e0c88004819705bc00040af82d20002054c0af0009029e05480048147029c00240a18142001203bc077000101ce039800080db01b4002406b80d60012033c067000900ae0158000805300a40004027804e0002012c0250001008e0118000804300140108006803f001400f8006803b001400e80068033001400c8006802f001400b8006802700040098002801b0004006800280d329dc0518a7500d1028e0518a6f14ee2b7a051ca7714f2032c53a406994f229fc165853317be01a41658a7d01460dc2034c2cb0a6629f403482cb01bb0b9c1bb406981960b8c53d806914e226343ff860b14561cbc1658a7d094e10e40898829174603545f0825101ba157c1c4828714e21ffc39780cb05af1b4c4e489ac850f0c3c1c6869b079e144c51d8a33031e2234486889b03420c942148a288227032c53d806914e226343ff860b145629cc3ee86d505ae18a406e855f139a0554089833517c20c3a034c0cb14f601a448a85eb12c62d42034ca7d05960a1c065872f14f628ac4148adf17ae037403487e106a6228c3ec82e90da626b44e4880113750d4e3f78a7d17462f8405d87c910f6012438a853d02022d640a48a7d17c2129c6388439091e124c6038c6912622b1a034ca7b14561cbc0348a7b066b28ac19a40698a620b2c53d8a7d050e20a45d18be117ae0ba4034428794f60e3c53989cd1456032c45f86f306a60a1a1c7c67505950e260ab8388871b29c4305898d0f8a0e3c18783898fee1f2216bca7b145629c43ff80cb0c1626345fd8a9d071a037432b86590cb62a6458c82d708110d4e5398a2b0fba0cd639788b68227044c5ed42e3819629f421c82cb129224e44a0853f0e5e0b8c4238bd7066a0b2c53e84a7087214fc171835d108e25244a2893914f60b2c1eb80cb17ae1cbc5158829172e1f0c5b38af705d10cd608e8bed01ba0c2632b87df0f650b8e53e80cb0596250429f8a73139a0b8c1658a73139a032c4a2893914f60bee51588290f8619d40868aba85c7047406e82e196a618c447b415594e6165c0aa42cb819610cc53d411d94e2191423940d5939e1612065ca7b14fe29f406a84390196143a06ac11d139a1b5406a8a210fba258c4268bef0f760c8c463870b0bc62e8208ec0d514960472128c7ff0c522a642b18b4a823b032c53e8b5314f6) (ReplayFast.packedGroup 6 0xfb2011c023009a00ba0e7c4a7091507360e781cd0b0d156e43a855b10e5135e2b884d70b851de6158828e897329dc25c87788f2b0ba43ca81c88f3b37ac7008e130f391f9622981610abd18160c2858684bb37ec7078e24846718143bf41238466048c12e47d1810e1d223e6c0490b32162a3e5c2a30092092229ac5351519189e313862c898b1e14262877e8f93023c05947b3912e2cbc44c47a79c8a100c723479d8d1a185c3f440898112201a3cccc31185e05740b181c682fb05f42074081810216323cac82510ed1df636681ae87a70f4c0e3475f8e4e15ea29bc78f0c061e12248ca6f0b2a21d43af8157160a14da214c59710ea10a424847798f1a1e1a3afc15702a6171a062c85f10b626da060c0c1018a06aa3aec7dd0f361f5a3acc7170a0d1d5e2e283a5031e0274196475394de00fc0b181008d7b1d240de416785d21e6435e416582ce0594545474b813a026c2b04741903620bc2dd473d86ee29d2259c1890b250ade53e818d0a2208c444d8897056e12cc2e247358c8a29bc3ef86910bce25ac2fa45bf886a11cc2b54007936a001c4d741ed8e4616fa036c06b00da04120f3c1e703da186a396ca750e2e188a391c089001629ba390c4750b59075653a81d506051c5e12f827315151c56149828e8e2700e4062802e8e231fec3ec85ac8dbf07740f0861a84b309642d646ab906a29f4253843d0d551af6192879505d1185e7148278843b25a410e87ed0c2d1ad6537810715560402355ca7d0a22062c2e2468794de0574081c087020518ce7428ea08c273a1474d427b9cee392c13d46079c4238d2150c2a11b7518066d38dc08be7342469245ef8be633ca2c1c583199d09be1378caa8afb09bc6524499869a3abc3558e98869b0d343558e9c869b12642be834d1cf1126624c8e868afb13ec13d86871c9913ee24b85ef1c6d125e225857d1c45112e21684fb1c1910b621684971bf110b61ac844b1bd10d66154842d1ba50aa615083591b790a8635e82a9054217f630986070bf318042f9c5fd0bf2160e2f9829f84de0a7a199c1f70022172c2c1426f850609ba197c333115622c419787108b6f202c2db45b593b616d22fbca3d0dbd17a6528872c8a93294435a454794a217da030c54900c10a6e2a3829a846708cc319425d84660972141c233050511fe2f4847e8deb39fc749462f9c3238b2267ccd719d5036e06d8cc6854b036c66242338c5e08cc5fa42999e423c9a114c229195d099e1148cac81b708a406d8cb084cb099464a42298dea133c15282990452099c62f46f584ca3262377c265192d11fe77f847e8a733bec29c45e59d921792142cec505091ab676182848d573a0c24cce75069b1a1c1a68e49093239621a6c34d1ccd1a1e71985ef9c3e15f670484fb9bea125e6f2844b9b9e10b66dc835988963692124cb8504910a8e5c18248850b0a1477084971da90a161ac8eec84f709ec24c8e5a84f70d34734426584f60a8c11482848493099421684fb04910cfe4cc86cd0e7a15f2031c60b14e2027430180628497140c2f7419f94f2292c260407f83ee021419f807e806f001c0cf824b006d0eb61d58adb075919963af8a768427084c409460f8e2e29ca10dc21b1481173610588488aab08742aa45c78cca29ba2aec18f0b8d156604e8a6d0c1d152e10085cc8a6b08544ca4437842a10da27ec2090de903f607e8a6e820f041c537445788ae29f222dc45b14f907060e08a7284fb1c4c539426b8d0e29c2125cb3310ed08a613e8229187230ec6188c2f0246092c1148c39024630bc6188c3b0d32306c60f8c0904d61562125ca6f029a29c460c8c1f181209ac29a422989fa092c60d8c190452092c60c86ab09fa152c1358c0b17e2099421684fb0ab91aae1258c1909fa29bc6028c090a9609aa114cc03181208a413546819c361bbc70e44af8756186c1db83b303da07c4545423194fa144453e818d0461122653a81870475121e53f8489090e293c57084ae8c43261c426889a8b0324944958a8c8497092c61144fd8496309227dc5811785109653b878d0d9e1d7a09cc475084a1a0409c44df92d61bec4a88853035d134604e80990efd130632287ca895f21644a7445d831a117222cc0af047511564bd894e85030fdc2018315049d09b62f58977085509a623a87ff14ea29c4258826380b608ea11bca1b142e2a3211ac60b0c4108c62588454845f29dc50f8236828329c41238ab1028108b61db83b31515036e11784df045a08c41338c61046a09a406d826309f909a6136812304d213ea117cc9d193608bc2688267850211641258c2904ce09a46094459987e1304125c267181e3034125826b84662fca133c23304c62fe2119c267095e08cc2c08bc484d309ac131c26908b2098c2c0cbbf178216040448a6e8b1f29d4253842f0c36075e0c281dd03ad074e6178c310d5a1aac0e441d190a625ac2c7887282d329d40e8816903a51c460e485538406071a2a8c5530aa226b2372c87510f6165c2a881c88d071b543ae44659d56119475644b994ee131425c87588cd30ccc19781c688ab0ad422a44918e2229ca1f6ca710d0e0e7c1f6448d891a124454545378cd229ba218c48f09262a2a1cfca710d0e10c4341421792f6261454640638282072410582c8806b292c46f864b129d00ce3928721151900c639187291519))) (q (q (ReplayFast.packedGroup 6 0x16ee48685ce836b21542dd8833106a173a0c8c64d03f2192c0d7863714de20b440e82c482ef01140fc853314f2293c26484d90fd20c540c88a6f02ee20b436b4177832214cc53c8a4f09aa136c1e88177036a29da0bbca73107605da36bc24f0a8a25b41c2429b87562b641d441918fd2011453c8a4f0992136441d81910f4620b453b8a790e7607e40bb8a730fba1b5c14d85710e460a041c047a389aa136c1e8417782ee26c23b3c85512e1064626a84db07a213642648045058a20ec3b384d909920114162883b105206423b3ca7302ee20a44d842c5870a2aac1bf429b94f21cec3d186d70fba07e418a82c50ece103a0c0ca7d03020a6c41b47e98fd220ee50f8a768de329e43cd86f0842b085454647e994f2293c26a84db14ee1cec4f28a7307a205dc37ac9b1165a26d2327c7ff0efd11664b6895087c329c41d1c09b07550dee057829a85e71f7c53b410794e6125408342f191a208040e342c58e76288450a41fb83f629d214dca7d014a161c2538a74832326c458d89b6820f011c0dd4045938a0112035ca1f1429011608380450a6629e452785250a56132426a84cd09b601ac53981910c3615fc42c8a7905360c0417f837b1192258c2a282c512a10a6e2bf806b14e6064430d83b503f229e41d1882f0c6e193c326864b07c207e40d78a6f10b2005400789cd103e1bd43f48105009221dc439896306f60a5c14d82f311060bc21d1c06b14e6064430d84590b260e8c53b47e992da0f24440887a88b329e40578a770e760e363d184751076019c22c43638c6e0b1632783e10589064653b8a790e7621c42c9816f10761e8c3228a750b12141c5528a7080d715fc42c8a77112e01ac53c873b03f2277c0c8882f0c9a192c0d786f5121a1712162ca6f00820ffc082419194f220ec2d687df06c61922083c04503f214cc53c8a4f0a4a14ac26a84cd09b611c40838a730fd2164c1db82c5071a0d7c42887a30c6e193c3228a6f14e2262c42b816f0322186c033814090af141c1308a74858b29e411682cb10ae20bc326864b058a06ba42bc83b0f460d7a428c83b03ce29d241dc4750a0d1d1653c84750e8a1e8a3f4ca77020e29cc53c81f9139e287c36a844507451f3e53c8a07062a1be42d542c590a21bd411682c5121a117a222c64d07db192c1e6c1af0e160fb21d1ca790e7621c422287a2836b29e43ee873b14de19bc31b896b0bbe16ac37d879a836725b44b1837c820f225c53c8a770e76277c2c981b3034e06d40838a750b12141c027802d08ea29c42d689870fbe0e8c537840301f9041e31b864f07c2041a1b1c03f14dd01162998a79149e14ac26a84db0e460d8c02284711176273c1af883b054629d41e68857040229e453b8a1f0fbe1f8c45c8a6f007e070c05781770b821fa45018007136a06543e747e98a82162402787e890af215c2c9817f0c3522ee53c8a7303fb0a8c39181fc91731f7c32783e110a517364dc85cc90771c8c41f83d18b26277a1e6c1df0e920f441e68430888b29d423a8a7d13aa202c28385c500ce02fc0e341fd907629da0fdc04f01eb09c411d40458e4629e426a84db06be22e453c85250a5601141518a7314ee1f7c537803f0c9201ae0fd81fd0459011653c835f0e4622ec41f844500d6232c02280f50cb5232e0df81e114e922ee53c835f0e46111453948b9912e29cc15184448cdf29bc2cc866e912f215c2c9861b10e305fc53a485782ea186a41fca7702ee20fa429ca6f0fba1f8c539803f020121260338506908729cc2d68a7508ea07840df80af0a0d20fe50f8570907b198423a830290771cec22248378302164a417c64d06290fce417823907e6071a417ca71028a024409e481b81360e9240cc1bb02de06f240bc84d12d6254a409c33b05661c52408c09900fd203e1fb8403155d2036091828312e5190632086f90b5209121bdc37b15ca0df23ceca75030a07742c446f58e161db2377c4770f4e21a46ed8ded1baa1e72132c5d5194229d45398c8d108a09944aa434d8f4e21a412488390baa0d32349c7a70d2509ee43487a704f51ab623b86ac8a3b1e9c28e45fd8baa1bba133c5d504cd17e62ea826484df09242ea826e84531754114442d849220e42ea842d1c150aa62ea883904920aa2150c2490baa20e415045ef8baa09242f745e58baa09242fc444b849220e42ea844a86b309242ea883906b2379a2bec2490baa15f22edc5d5049217f22c1c5d50492160a14fc5d504920a7a141c5d504920a0a091c5d50492048a267c0db099d11fe23b847e8bb311dc2f2450d90d21bd2251c7a70bb110763d385da84eb1434251841d04ea14bc113418b8316164a31fc63f11be253a035c1bb00d60702405c4a7031208ea404c289038d0cbe6e5832f1b99201e53f8ba484bb37cc13c825c8f9709242ea8ca10b051d0e0c685068b3b1e04590877e84671ffc3a18232854b1e3c2ff878285471f7453b40db8baa0a941518c9f11d6201c06d42a384ce036a124c2490f9629bc2ce82a28f4f391c72287a712f229ba403c2650451014e0f980530db9201653b878f0a5205843c2480387f6100454547fb813a182c1d447f78ba6260c1d747f1855a0ed42e747ed80aa1fa64c38a7089170fdc1f743ed903e26ba077c2b5082a0eba074c0ef01d20df202bc0571189002e00585ed0705013653881c90b4e) (ReplayFast.packedGroup 6 0x1bba23bcaeb15d21f2a1a6caeb15d220dc551834c850b20dc5758ae9154611dc2ea88690f4e20e41248499050917ce41b86e68bdf20dc342434f906e0d3a137cae904dd10b641b8ae915d62a8c21642a195d22bac15045e595d22bac2f745db95d22bac2f2444b906e2bac5748aa3089515f6574857c8b072ba457585da853f2ba414f412395d2048a267caeb099d036e57580db16790d6641b8dea81a320dc6f6403d807a0342154caeb106e2ba415486e7146a0d62285cd0f19b61b121cdcaeb15d215f41cd88eb0b0513e627c850b15350ae62f982b883d3167c33141e783ce07a411646638bea2bfc2f8417d832a05f22cfc5710cc6170a025c59f009629ca465c61b067a0e1a1a2cae914e2306c467829e85072ba414183448c23151c30842838506048c56b41659316059413548bb94de051c438481b8a22206a458c3b901220eb22eecdcb0bba3732406c33d0f550e9e1d28ae5074d1eae30d87f1075602440e344fb8a521eaa03dc37d00f60e1215dcaa309f50906551863b19fa090468886531a4e19dc15d834f12861a246e1874d1bb21a5c6f6880d12950aa655182a885432a8c150435995460d6211cca7108320ce404d83ad0472186a455c3df07ca0e9244bc1c70c360a541c140d181a2015401747d1870a0e0414a87d0910313bc2788a9a8aab13c42aa487194de00fc35a48578dea001c0ca81c890a723544f746a3930e1a8a364c6c913351cfe4c3864512c6254a31cca7100b60502178c63905e1147e3f9851f0af1183e3078b010af1178e53b85e30e7e15c2236c96306e90bc623682f090a327ec2a04177949605da1bac98106e9210e4218a7c9093063c53a8a7d09621712421c4b10c3920fe04d8419074920ee3c88782845308a455048379bc637841a0445987ee116241ac0b9017e0e0a064c0c905160e0a153c96312da1fa4144837c81ff29bc0d580c101fd0a3e153828e903b021c07e80a90705187653e85050c39204e53783ff008e145a006c0b5001920366ff8eb51c263a8c71486c714011f6e64686c115251eae26b81c88ef31ffc314856a8d63246435841f1903e1eba0f4c1e903e2186a3acca2304351a5653b8a1f04211a4e53a83b707661b7c3ac450d8d26143220ec41d0a19147620e869484cf099c66042298452330a286c7ab0a19128628e84a089f709ec41c82490baa13ea28ec51d122d128e71f84a28527007c149473194de051c05a81048e2325d43ed441b883629da334c7df10a505d60ba883680af02dc02b445d8e2229e2199ca7d0a0a1172006c00d066511061728778830311040c045fb85b210ec40945dd915619a4458896481f73aac756846501f512ce21e84b28acb1cc42ee85fb0ac91b062fe86c08207040c537408f94e2023c09e47e3887610f40d547e1851e06aa3edc5ed0f451f3e2ca88788f930f9c14747a3905228ac47c477988761de2363ce3d0945016602c802e88371b1c3c6866487df106c1f7474d8d261a5237dc2b514f904ee538813d154e04ea14bc82d052d16de2db89dc8d7b245c71c851c8d3332cc0188cb482a3054434c8a708a3f147c0e44607803e00746188c2f0f320544537890b14e116863ff8a7089bf153459285aa89ab181c13d446b94f21fe43ed85ac87a329c44c38560871b1684537437b94fa129c22d8adb13f90d165378c051019075e0eb8a7485e709345888318859f2564588894e85270b243e4426994ee1fac21241b591a6235c0d7419193aa09a20c0c34505260b3c3bc41778c8a049646a89830a8103ee2358a8a81871ad405ac0b5016e06aa057ce291d6a38f475184a31401011615a85ce80830dec0bb804514f2132426a84cd09b20d7c02087a3015e030c2eb80fb14e605d453b8a1f135e273c53b8a1f14f2049423689fd14e904960e38201007e29d43a48649042223444fe40fb8bae27344d7883a81f31f844e58574808303e42998a79149e280c2a08b3501f214cc53c8a4f140627ac26c84cd09aa1324022837b06be010426d89510fd21c8c53b87a3015e175c2b88a7d03020a8c3f18a7312e229c412687f1038e0b2401f86b514fa15042e983ab024a207207cca790c9607e432681af0c8a29c426c84cd099201140c8882f132e06d2020c37b02ee01140fc853314f2293c26484d5099a136c26c863701f2135426d804107a103e607c874d140e137a07cca790c6e0f441798a7512d61bec06181f90f9e20fc53b87230bbe17b437881af0702074407d80f9071a273c35e47cf94f218dc4b58a730f9e093a020ca79149e18dc1bd84d5099a010453c835e86f705dc53c8a4f09aa133426d835f07a20e341bd8a7914de18dc17985ad08ea02bc40e8a7c86f70dec0e3481d94ea129c424880a871b29d4057846d13f905de2998a79149e05dc40e8177008a14cc53c8a4f0992135426684db09b20e341e8481d94f229bc31b8a0313462cd42a047e992da258c1c0438d940a280c4f58a79071a1934325870a871b02bc53c8a75049e25b44b18385070220b43918a77071a175c4e689cf14fa06042b88a73094e161c14581c70e9200fc32446d78fba15c21c6c5d71359030e41688290589010653a80af14f229f425385870b8a029406181c700820e3453c8a730e92125453b8649108505de26c84cd008a29e40fc8177105e1914538864d0c9606bc26481910369)) (q (ReplayFast.packedGroup 6 0x29dc26c84c9099a14cc292852b15ea28644d88a77143e02b44168a790e7607fc26c84cd0a662bd450c872306d20dbc4268a6314de021c09285cf130226ac1268035035e22d411788b311722ae2092ca190a66133426c8369015a29dc1488a6314de021c4268a7914e2191409287f712e20ea44fc809d14ea1d244d98a710c8a29a402e87ff0ac126c60568a79109a29ec05689b107720d8414880ad14da29d253dca710c8a261c4b88953140627e43f483b9054a29d24ffc1830d250a9650f8a790e7627fc1d08aad031e0a9437987ff05e21e1c3a786f494db29f43a489ff0742129c0c281c7009e20f45378461007e145c038825501a608b241eca790e761f7c41e4a6b94f21f643fc85ac94d316240c781d50ffe1672533c8b9045d298e4b586a10d46173c5384a5f865229c2520ca75095a29024d8c5cf0fd21a8245ac64d13f6192c38586cd136122ce1d08a74819f136406780ad16ba133453c853314322f9c3228a710b9e0daa0bec21102fa07222f1ca771456178c385448994ea12b402d848890271fbc3ee87df102629ca149c7930525169645a88b30b49056e537808707f6056c07e40a1815202841d54a5d810e1fa24fac5fd14ea328465489f494b7007400b80910c360eaa2faca6f0bda259c2fa40a78106029c1bf433b86760acc2e74a59877202440a280b2887b29c404883ad015215ba21dc43d0876030252bc9cf06451f562cc89cd0e310fbe1fb83ee8f9f29d42838a110e91070e53981e1007e070a0dfc37114f906ee6db8a850fa904de45387ce812b29c404a813681e306fc53940ed81da03c40dd4a5194e2306c467857c8f2f1e5c0b3416f9b462712089c11302de26a21a0c34114870ed41624a4183c201440ea4a3f849e256442a89fa947b114c0b68212940f108453848b58ffa22d42d246058c8a1812495c2ab08bd04ee53882c9038e022c09d40b788ea281a017c0b7005d18163ff892a88c729f4231860494731d240ed4a3580ae06aa518c8bf142d15e63ee86d50af1091e05a8246891309c424448ed9d4623d4476432b92ea166435b431d80a20cac18e4a298082150a50dc2710c45285e4c18a098c8a1502055c09f015626a2503c18f047511a63ee8a8088c7118c23483f493eb221c5e949ef8ff215ca21bc14b086d1e060c281eb03b113fe3c08b250f05123627f84f5091927962808a8a93c329f428188e0910f1b04443419b9c0e1e9c30b86bd0946066a4efc73b0fba2c4a047ca71028a023a49fcd0d127d27760918283177525de4a189768fab370c70387d48b8f16542e344a9895229fa1a2ca6f180a0d124e9cdd901a1125e36c852114ed10b621684968bcb29dc2f289d293b7048c1418bb493ab005c04388ca93a7148436c47d59b4614646d58dd901a21f524e4c82910f9220e426888310f527166db8519093d26de039858a906f33bc41b42bf825e0eb214cc299057d04fe048813e93371a5c6fd8b491c2a02ba473c51d1c1e1a5c473455591ca23021f7c0bb07dd095e12b8554855f0f9c1574995939e12540e845098d9a1bd21d1c50907451dd645b87750fde1c8c28b4993933615c24c8c7fd14661e12271caf309c51f8627887e092f7048c30c49779b8618b66ec894a8c273a2c74f8eb70bc211fc5a286130c5925ce58a85c091cf2d2471288e71d6920de53b8cd90a4220da4b2ce8b1d3e3adc2f0847f05320afc309c8390d5a3acc7408612903b368c32947d392aa1f4a3f0ca6f06e60de4277898b07191f4652687e08ca718041ac46519d560bc475645ef87fe1f42008ca6f10390036008801300190cc6328865285330cc414c40d181a217ba4aac0d11c01252e0688dfe84cf099c595422984522caa49fcd2915a507a60f48a6e86ab25ac1aa4931932229e2066c0cd14e113062608a788ef31de45384293803a0a4a331c66314dd213e05e87208233017423a811904d519064278640901710f40ba469f901629d202fc05d00bd193e6188c2f0d3e1e6216ec60b0c9d00f616e803c92571cbc3eb49259a1a0ae2491c407035d23b635488ec833728047448ea31d3e3ad475885e10335070645d861a837f070454f81be84cb099459447db8fb62ca248fc7a505d12476391838c923329d4650884505511c4615685ce86430ad4190453995da1c420cdc47f0d5a0cc429c829903360afa48bc3f109d524560428a0a8d3f082c34f41c38386175c4d7490b91f229c209bc271026d23e604d827113e913063ff84c091db3ad45a448e79d46128c500435993260d62471cdbf1199168647180bb0b41238e05e846691b70ce411683ac8fab36dc28c87d491b33aac55c8eac91a32a1c48348cd9baa0d6245ec78d09f921a636387ca907314e40cd48378d8a1b623eacdbf0931142e672850a83a7082c0e9450b99de284c67b850a8fa7384c2c1c68d0c2e1d34363869714023a8c75a85e111d90c8647383208937160c24d40cd819a025c09b47cb8d2e28043ea47a79bfa383c2f9c2791c49127e24f85f28ddf27d453846e794e22634305856a877f053c1df80b28c4f259c2dc42bb88fe14e415d404d917a0132150c2a10be50d564c383548bab2264581889c892f135413c42bb8662066c313427b906e2ba457582ba849320dc5748aeb154609ec41c82490baa125c71a4241906e2bc4120468595e21f4a24cc83715e2) (ReplayFast.packedGroup 6 0x132426684db0a662864011802903560eac02085d3010e254c087896d070103a616486b481a702e42e740ad94f214cc50c89ab01a602b206bc0870719034e32588d50e7628dc05340ad930223542a0407394ea034c000882d14f2027c26c84c9099a136c29985250a562bd450c8125027e03a40b488c91406237446f80d714e21914039885908f2254c4b686f30fde1f7405684ad03ce06f401f8ac50c3502b61c08085010e28a2039ca71030612b42bf8a7914e2191424789cf1522175c36681af145a072c4a98113015a05cc14d80730fd1060e53c86450de505a609f812501a614cc50c816914e2035a039c073035505fe36f85ee822729e453884ad0e761ffc2bf89cf15221d3c3c3818f11c1035e21080d681d304fc0928a790a6628644fc811310b2253c3228a0701d1044e4fc813f024a034c04f84d9099a14cc50c816914e2015c210807b022505a653c8a08827f286429984db013e034c09288d514f21cec09f817714f104fe09f81f9143e28dc0b48a14827f29c4011813e82d3265c42841259302049209fc543146904962e9898701d1044e37d83a481d3034c53880d7813e136426684db14b6008c0208543019d02fe0ee80be81a700044168a79013e14cc57a8a1914de18dc53a80d3140623544b580d710b20bac4a985d300e229e439d87df0cc211d453a84ad09b21334292852b00b601ec074883c81af12b42bf89cf132a035a074c169095d039e0e880d795221b3418a40d394f218dc062c96b049d02fe0c18506815b29d42568a4114ea27fc30d408b835a26a2040c08b0101029e50f870b142901ee0488097015901665388145027d00a626d8023077202b2000c09f09b2133453c853315ea286453a800111921514537802912c6093c05e864514e229344268b9116d2168c0208218805328642998001119229e442c897114e224b423e84790a8a29bc5108a750e76027c26c84cd09b614942958af5004601644b6836507fe0fec40783db07aa0c644c285a307560e8c020809d0356009c015802903ba07843d58a7c805326a4181818f08ea1e2425f8a7d08c61eac5d38201005209b202cc533143229e400088c90a8a29bc42c897114e229d426c84c9099a01640ee81e11196021c3a48b910fe229f202cca7108fa29bc53a84c913520164020817f13a9016626d8a6f14e2008c23e847910b2288429988c914ea027c26c84c9099a29e4292852b15ea286405a81ab004e00ac4b188f116d22e9c39189a5071a232c1c382c308c500a64e38be88047025c006400189b2132426685331432000442c847d004601640148a790e761f7c31b85ad08ea2164179896d0652254c53885d3085e296c0e381d714f900a61c2807114f21cec3ef86370b5a11d4014407196ee29c202cca1915ea14cc26684c909b229d40008859004611f423c8a790e76027c26d85250a5629bc16286df0772010402c807113f227b403d837d0e4602140d581cb004e0c5432486c90ae101c653a8859058a0ecc1db83b90dbe25c453880b500e229d436f8723010a06ac0138a1f174d01c61be8a0b101e0f540d587ed07ea009c53e8a7114ea1e7416481c714a601c41ca80d3074101ee537885914f225b455580a711be29bc53c873b016a26a4505818f0356072c013802b062a192418181d50d9211d42d6859d100a1014322807a814f29c4322832680f707b4308855880b329d416286df11aa26041268399072625c440780bd14a629c41be80e90592039c08981c48047008c17983b5070a29f44b687f114bd008e5378a42800329d40008a7d09b213242668a790a66008c50c853314f21324322898700b20d042a0405996ee29ba011ca710fe2008c4c0860c804729bc16280bf00f5000653a8a790e76136426484cd0a6614942958001004629bc3ef866108ea1a8c538805900aa29f4253858f0f3a1b7411d842f0b9e1d243d5844d014e104c2918a9a80b314cc26684d9013e00040118a6f0d4629c453c873b0fbe198423a860d0ba6296c02081ab012e0eac014c58f14f9008e53a8a79013e136426484cd09b614cc292852b15ea286416281e70772213402080cf14e219144c3897112a6280c4fc89ed12da0df439180850356072c01c8315004600a453e8a7914ea1cec253879d0dba075430d8475024a1f1425c8201033e273c0e4847b000d008e01c8a71118a008c02c805d038e29f425381850b8a161c4868ab9018a1882067c0b5149a24540d5400194fa29d4000853309b2132453c8a19019d01ee299898111aa13642648a7915ea28644078a1706fa01ec538808500821f42000c5331302235404f84d9099229e450c80010ece215451f8a7105e625b4537837d00f6293404280ad808206aa04fc0ad14fa027c1a840cf94ea129c53a898111aa1cec50b86a10a8229c44b689fb06fa01ec39187491352061453381c6813f286457a85330a56149426684c909b2033c53b80ad10b2064c23c847d116617140c7845f013e29f406b8aad14e9035e53a8a7901ae186c1d981e7116a07fc50188d513f20ee450f8a790e7610d42e98987074a29c404e836f085d10d63068a6f007e19241d485ad0ae616743c389fb08f610d417886f4916b268c4b88a6f14e200fc027846100e2034c54582610b1d22ce1628a6314dd0ea623a87ff0b1e29c21b7c4750efd0496324884e815b))))) (q (q (q (ReplayFast.packedGroup 6 0x26040fc8a75013227ec0c38a4b0e76287c3ee8a7d0e42144421c84a70c46019c283805d115e0adc10188b705d101ae04a81f914ea0b6c04c89fb10b20f8c1ee8187149629dc39d8a1f017e04fc3ee86d5139a0204390840f00d629d404a81f9013227ec53b873b149602fc3ee872107c60f7403c844680d701ac49b83150b2219aa035c06b087e05cc53e8b0706f6144425382ad014a019c0e3861b0126028411280b280d71f7450f86d51496039c03540bf87c60f7404a8a73017e2a0c03cca75030e29d453e8511094e1f3c0498079075502fe1ee8a75012a29cc0fc809907d211d4139827104be29c44c38a8302e627ec53a8a7d094e16140d3848f0926075414b88da81331aac4ce409585ce0f741f183eb10b21c3c40880990b1a1c8c1528a7501321634391866f14e629bc31b896b14a60254016805d14e209c40fb8a4b06be29dc3ef8635057626044c281e9045e06bc11b8899095202fc11c8a7c857729bc4b5863512b608bc18a42a583ee292c4c3881106be29bc53b896b159e1f7c46e8635045e06ba11bc90d1066206c53e41e994de229c45288a1114629dc39d81e90bce0ba4104861b074507a653b8a6f0cc607a4357823685472f2453c429d84121a0214bc05d0e950a4646181c8851f20b435b42858bb20a1415d42898006248a140ce1d07960f4a136ca77143e0cfc366833684570fc4207405180a20c0a0d1c1a50346162a054c3f7010a08641c6838101522022081c14502050326064883508b508661fb808506f90746148828e81072bfc43b4079810601e410f41cd905a0e0a033c50700ce08ea0e5c54d1646119a0e2c3b90701070e2b0814d0d1d066e2e984150a8105a653c8a4b0e7627cc5e4413f94ee1cec53b86d50fba1a52092c7c90355044e04285d081cf2c9c3b7840e81a738542c140cf9d6a3a8c50086c70c2d03162e9841912a502e62a1838a815b246c4908a8c813f0b24230892a80bf188c2838067115d00060008a7100be1b42000ca75000101ce34b819a80c31c8c2b840418e46021c3374001943214cc2958525099a132426c800100be0184039804113d6281453c8a73010226644cb89fb14fa1d142538541130202b418189a9009e06143d54061800229cc04f80611332027a030c6cb00c1027e53c853300be28642e9854113f6265c0308073800229cc36a8a7680c3286453c8533008229c402f83048083010453c8a77000229cc391822a808300045398a79054601cc5378a790082296453b873b0f26287c207404194f20004539809f0dee1be44e68a7500e629bc02f84d90992136c29985250a5628640208a77143e008c0308a7d07da1d1436e80ad83ce1fa412740618dee1be402a81ab03fe01844fd8b6d05020df204fca7906be2a0453c8a190b56192c0008a73139a15dc2c8805f14ee287c035877114c20f32040c723054615c2035c73b00d501ce53c85330c6e286402f80c480c320b45e6405f94f200041ab403994e202d40d58055028100060008a76805329d425387f1085e00fa013ca8d13821452000c09f09b2132426d8a790a6614942958a19000220b40398a7d004e125424789cf08e2287c426803914de017c50c853314f200044168027092a273c426803914de00a453a405f94e219144c3873f12e2254c501896d1522044c2eb86cd14ea12cc18a81cb035602141538381052e08b414e825500c2070c02f879d0c3500e64d18a0301cd00a6013884d143e11e44e78a7d015a027c26c84db14f2293406781f9096600a42eb8444804f29f4056800109b2133453c80270c6e19145378a7114ea129c01c8147028a00fc14480d28073136c53c8533004e19145388a750c6e29bc05e873b013e136426480b90102168c2e980390ba6232455940398772021c52c83810f26203c4f6882f03f206ac01c86b50fde1b3420740b994f2009c31b864514e229bc26d809f008202e40568e0700e629e429980270c6e29bc53a864514e200ec28c8db71b4634646028c1b119e0a0c2fe826f108a251c650839b14fa015450d850b16be36ac6df88cd045233a46728cfd0a36291c4a18dc31bb22554709861701b618ec24e867701a21a3471886c7083a02f40a0847519de3afc01c8521094e192c000873b09b2133450c87f10d6a1d243f789a91502336441b89c5024a0da41b0838c824b381c30b86c70f4e1af454385cf0b7611347558e970d2e3a8c4b2842d133a1e6c64640b98356008a01fca750e92071c0c289a8804f00fc5388a7d015a29e439d84d9099a14cc50c8a75094e02e453a803f14e229f4056809f09b2132426684db14f214cc50c87df14de009c3ef8a6f11620ee404385d30fd20e72013c04100461fc406781ab0e92009c32440b98b5a11d40eb842f017204fc4b68a7d14f21cec50c85ad015a29c426c84c9099a258c53a84a708ea10bc0eb87f1075204940e3413f92d629ba05cc7ab1582174c05c4125810e0e0205cc85912a500fe53e800114f2136426484cd0a662bd450c898714ea129c0928a0313f21a8c4268a6f12a604fc3ee80b9007200fc0b483b914b905a629986a314de29f453a84a7013e136426484cd15ea01040d58085054e1d240e380f10f3a075c05281cc817329e432486df0fd2021c15280b90e9104fe50c86f2824b261c243411394f2277c383807b8daa2a42014c07b09b2) (q (ReplayFast.packedGroup 6 0x15d64a18dc4845f08bc67340db845e036a114c22919cd15c61148ce88aab08a406d447788ee1b12296c47719c90a0e14186c0896b0a0c2fe412382461b021b4c36914f102e605c8a7e844f108c1134021804229d222fc4b514f10ec6048845e82070ec453f40f9820629ba070ca2701f1037e07080de8033006453a415994ea05645be419790de21b42bb415982b2301414189f51a3205646028283032d0e6e68c82830bfa08a44fa852d15a2291c1cd8554879706d450b435b909a23ca0acc6371a3205645bb8c1b0246065e2fe82290a5a1f020acc57104ca1f7c4fa8123183215d40ac8a2f0e6e15343cd8a7f032e0d6c1e5457593ea048c60c87df0e7216b433e87df0b5616b42ba88208ae3306c2b8439b994229d45388c1b119e0e6a280cd19194208bc677850113ba2b444fa88408b0f106447c44c58c7613122c1ca4715a113162628ad08aeb30642b8c12313e9156609185fc8aab33a46728aee8a5b036c62a426f94e2306c467826e8a0333bc06d8c5084fb09f453944978bb6125a255c96b0c6e1002213c60f14e5105613b84270829089e13b85010a5a089a18cc2e9063230ca0d9c87710ea20b40d9424d8956108c1134195949609320bdc17b032a1e22297c9830791030e537801f003a0b2406145239c0e097228dcdf30a2b1bb42f9450b8a3236dc6d189431b8637640688e07037636ac6df88cd0fa628621a5c34b0a6613aa276c3b5000210e427644f794ea016c25880f4856329f41588842873b27343ca427d873a09f2161ca1f058513a67408e89120e293c34244e794de179c337402180b61aea00cc021003a0064253803e89c729fc299884689bf2f7c4f044db94e2106409e44d994e210642d085a2899b29dc3f58682899310e421441bf887e06fa262cbd9148d118e537863708c511f60ea84a4876b139c57a84e4853b261c31f4043808629ca0ccc29d00f102b60568e1a8163066405881b282cf140c406401380263064091816683270cf41da87fa8027064c53e400f801e09fc23e8013175111f653f84ad06dd0cde14186188327064c53b42558c162634347419382ce095453a819314fe0ddc1328c3684ab28644ee419382ce0a0c6028123183630b4539847d14ea29e43ef87ff1882310c0918c1b14ea29e43ff847d050630143ef8c41130e2394426896b04aa2d3453f8b59067a129c4e78c350246306c3ff8283180a1e84619833682cf1f6c61040f381e6050200ac8a51146064c3758166801f003c00a8ba8897f107c45b44b9869620fa25ac637126112be015875a87a718dc4c0881687430b2460382ad074103d653a818d01e904de09b88a70b2a0f4a254c1b5088912965098b7a88fb048c1418c1688f320043fe44718a2229f2145ca7d038e186c156838505160e82234c067115e141a231c62714dd0956091828318361a8c602415f845a186c12a815f10e101863348061071909364fd824c866f140c22383370aa911466db851911c5113e2278451047511862f6866c88bf02743bc445b89e2079a223c5030149010e02181e1037911164b5837487db0fb4539429194e2182c3ff8290888729fc25282e706b90a465f6898308e60a4221ac7ff0c161312216c7230cc910a628280a4882f29dc39d840e882b12d4113440580ba12a411d440192a62cec4a843fb8daa1c62056c0ad1c390fd6430885f0aed074e303885d03a617220aec15d010e03f2028ca7503c201421f6c5990aed0ae623b8cd90d8a0a0c4438b6514ee148415c43e985a629d45d243db939a26b21eac6c70d7a107446841c5810e07121e9cb2d10e90e7e1cf826b02af055c0e4417f82fe06f21e5c28313b630020b4c8dd11be29e43cd8168876300045ac43a399b229dc36189dd16d50e7658f857a80bf29d453e818d094e024c02f439994ea01540b94397924e07221cac33d0c360ec21c9ca710c8a261c1cf40df81be28b412243878d9e22f21b7ca7f0a860d721b4c72f08d10d9653f8533088e0b6c24143618d02080403c435f92be2a321abc503067a1fc21a8c3f701ad0d060278140867f0bbc526433787e227b4275407b939a01ea194c1c904161d220e7c49505aa073a193c72304850c665968878860b29fc173838a85fb37ec179ce15019f1a343a68697019e2d22167c6030d622442122c6f904890b0e27184e68577253c1678959017a25b406b42a5831e06343bf429792ea16644e689c885030544059427f94fe0bac403426d92ea28944e587e70ae9099e02e879c81af29bc16480d7038d097e297825e84c729d425387428107020c43d425f882e089a12bc4f713c908e62d68a7508ea098a11bc0b5023229ba117c267196608a42fc8acc815302a4537422594e20bf4174898f0b7d07a6460877483971d1c13641a3885229ca0c9c56d0f2d062e52588f082e7286c53a4119978e29e2089c40104ad039e25489d6817f110c102818a814b13a427040a1839629e204cc347022502560438a588103137c53c405785d6015a03cc2811c35006e00d80170b9100b60168a7e80d7064c13f85c4805b29e417782ed07d20f8c1cb87a910b20fac53a8095030e07e452583d7013227ec03588d51302256c4b5807914e629dc39d8a7d0a2210e425984a71016284404087cf038e1d2439081d5005a19a2040ca6f010e068c1c6850703aa057408c407994ee) (ReplayFast.packedGroup 6 0x18dc3ef86d512d616644e6857b08120334076853300de028c43e40ed96a629f2066c7af01471b5440f88250de22c542ef8664809706d41ad403d8daa0fb2005c84d0ffe0cf4538803d14fe18dc00589670bda11d43ef805d0096174c49e80a30f4623fc53e80298a0600a2025ca71007a293c31b800b12ce11d402e804b019a28ac5228a4f0bda1f7c08d86cd0ec210f453e40cd92ae10640668a7d010729fc34f8c64809720a453f899516b229f201ec7ff14fe00f431b800b12ce03b42f6804b105209b404189e30235020e4ad87a30ace1fe454c88850106271c10b8581072d012e2038118807b12543ef800b0bda012c4b3863714e20314076847500ba28ac01e895300de028c14b89930e92082c27d403d8a6600f2076c13101d900f65388419007a03341f3884681db048423040b390b2129c56040a394e211d404886ef027205442fa404b808e012c231400b867a002c05183d907ae18aa051c84d14fe1f7c31b800b0cb602cc0798a4f014629f2072c6d50fa9028e4bc847500ba31b41f887ff176222dc07280a301da0ca2079c65b0c6e002c4bc89530ba6100433f81dd03c229c40b38a7c816729fc00589790cb61b7c31b8a4b0fbe017423a89530cfe039407680f314e2174c20081dd03c2053c14680b30ade1d2404e820b162a29f425387ab0a2602da0a7c00b12f218dc525895308020934005867f14e2174c32d82e3029d093600589790cb618dc525805d08ea254c33f8a710ba610040ee81e1049a0cd453e84a70f56113c2c2424d8cfe29c42e9865b029f053c53e40f38c6e292c23880f2829f07740f084f90f5503ce20089530ba619fc1f040e581ca03ca07bcbb70b3903b609885c681c7288c266406f90fe22144a9400b88ea1f7c02e8a7f12d601bc32d86df00160fc43ff88c113a2028c3a4820b039210342ca80e3070620b442688788017002c5278a4b14fe29f4636406f8016293c6218a7c8017002c09084750fbe017432d806f07e21ffc4e888c10392082c3a480a314fd01be3ef86370cb61b7c4b5800b024201bc1c087490e46082c58a824281d7385428a406f877201bc1c040a389e2077c0f18a710166220412b852b049901be391847500ba071403780a30cc619cc538856f109a0312059ca710122053c209856e801729fc005838501da002c32d81e103ba1b7c075811901661c8c44b8793050229f40ee81e1092a11ec59d8bed0762310c1df852b110102ce20383f10dbe07740f084950a7a18dc3ef84f30bae1c0c07b80b2887b200431340b3912e1e4c05940ed80160e14005853d0c6e1f7c32d80eb07e2046420380ed0e4613cc2eb870301ed03b632d80eb09de13c40ee81e108ea017444b80ed14f90e161c283f10fbe25ac31b884d087a179c3c68318887b135c336847306310e163ef80e312d60df4416884d082221e207bc0f70b7217c44b081310ce611cc2cf8253041616bc3a4854901461aca07bc0f7020d03b65bb843c81670a043ef84f30be2175c381809501da29c4059867f07610a063398281012229c2075c6df001614f431b87df07020e142f78723052a16e42f8874912c204c4339847302a21acc35c81190b6a101c129400b80161f7c071847500ba03ac36f838107e225ac3ef82430bce177c20786d30d9a1b5a005ca7f0fbe196c36f81e103ba170c1f884950016103c3668119080e06d453e847b8c6e129c21c87ff14e217cc243400b8fbe002c08c865b0dbe11ea32dc47500ba03ae36e8a7c81c725ac31b847500ba1c8c32d866d01c603ac339814088f725ac12187230bce177c1c083f1081e11ec36986d7945a0c62368c4510d8510f6538843d0846104c54d400b80ba18dc53e84750fbe1b7436f800b0ffe0a5453887490b8622c4211837e8b870c9c1c0437f88262202005c7df06fe002c1f885c28d9f25b41fb89588d9723541ad46c9940238c436340af815e187a361ce970b1a384c13c86c28d8b384c361c62f1c521d3436388948d833a0428ac6ed0a2a38ac25186af8a3a22521bfc385058a0dfc537872312f21f7c2dc459d9b461804329859d05f91aae42c85d307ba253a230c7df08c10e861d08a7c8307292c0c1435b92d60d6a351c12110ed15fe53b89d10fbe29e2242ca7f0afe2bd424246a1887e12044d98a7e85870fc41614695903e1bf205bc785016e1e0a342ceab13823ab2341ce070f4d03464e98c6301a119f674b80d28cd718b42ce8c628c93232431ac33d069113fe3c280b709fd0fb653989cd07d9189e53f8439094e1e3c3c6884d16b212044e7896b0b4a21d443d85950dc50d065388147068105b6472847508cd05860b0816d09fd0a0e1418b8919420cda30cc94711d6048a1e1cb6111d611da1dec7490e221d241de83c31535184653a81e71351183e28182b512b9181e2818421056a0e9a163c4eb14ee0fc436a86d685670acc16345798af229ca24fce811be618b424f862f0a361d3470a86170d7a1b1c46845fd80ba0f422a2c11b0a8917ce2e9898102cd141e53a850706060614027861a8bb7260446b894e8bb316644b588748ba3174c20c85408b8b129c51c45bf99ee24fa091c123171216ae650897a8b4326fc52344c5899e13122c1c5550ae218ec4df858280c3018453b409f813e29f20afc15f14dd16766ed894a8b23376c4aa40d19bb603422c6cdd912a9))) (q (q (ReplayFast.packedGroup 6 0xe6e6f9852304f222ec25188d9083a3a0466c8a011a3211dc35386d902de1ba42508e891d4a3ad42f0847f173e20e43568eb11d3e3a542538357007d045e7188e071b6e008c60d8c0514de12d413786190ae226fc61380131612155431d849d0caa14644e98a73108a32342908cef14e2233c75f8a7d1d2e2d4c5ac87bf1b4636ac7408dbf119a1644709868d0c2e1d343638a011d461aa408b8df30a4609e435e861309aa1ba40b78ca105ed02b6340871b01590d3623a8822865f25a407043159dea148c17ec6bd150e13a217bccd909350bd62b887b085871b640b7428b8ed623d40f08b41079d0a167558ead137a23d44e0869c84930d3c0ee862f0e9a266a077ca7d056a3a5c30d87f701de1fec4618e310ed621a20e2c1c505150506538835702820514164821d830a17120aec15d14dd076e158875a839f28ac6e581cf05ea07a20e7c32f003a372c2ee82f70bd61e3c60a41bf894e076a03eca6f037a078c3a4808702b6024c07e871700fa087a0d3cef516f105f63ee89cd07f5008e0118a7c81ef3afc4228cef1be617946d68bb701e61674037897f08a1018636c80f6806f33bc0d34035836a0bf2011ca7f004601844b18829109a1efc3248a54804729fc030884d067a0b0c3978349043a129c21c8b59067a140c27684ef09e20174011818d14220922011ce9700c20fbc1d7833d0692292c28c8df30e5e1484718805d19de00d420383fd0b5232844f980a1191a11d434f8022806b0fbc6f9851900c20ebc19e8cef1d2e0d24525884d0a4238c401a85d70daa1b342598c8d062a25c46508022806b3a5c5a9805d00c20fbc1d781bf0f7e0cf4253884d0586140c6f98a6f000e26d44d7881f006a07e4650879d006e080420681210b4e186c43a8a71067625b41ab81ce806f26bc4da8cef067a0d24525884d0a321cbc2908e3102fa1f7464680230ffe19144b8870d13f2219c3e287bd006d00d6253843906ba1efc19e834914962134161872f062a0f344fd8971006a159412786ab14e225a445882f114d60dec1cd8185040217ca10eca730fba273436a813f043a053c08488b7082e05f40e4870b0f221e2c4128035135a26e410b4249891e129c0ea872d0e9206a40d6815a839f02d406b40239d02381c13c8db7180a12d466c8229108a32a44a38bd90aaa18ec6718cf7127e127433b834f0d121d3419b8b61124a2c243168e131c521b1c5008ea30d5210e45378a711836233c011849b1a32073c6d682a108a2368c3418249069a1af474586331d663adc142439b949621344fd83cd062a11542a08565130a26ec0e441bf9b6e211460284b5067a336411483491496213428c8e8104f2381c6f985211c6229bc4cb8a03133206fc3508e971d7e25c44fd8da314e2306c13786ab119e186448582331a320e6c5ec8cef148e2e6c33b81dd1b560d3c709862f1b7e38a43a688cd0d8e148c50086bd1d461aa430984d50dd205bc36c81a796c2069a1d7c7bf067a0d2421c84a70586140c397805d056a0d7418b83af074a1b7c1d4809d168210244fb88430efd10260ea872f0f121e3c5628bf70c36080425b4037839200dc3bd42138fb21fe43c5821283371d5c3c389f903350fbe030819507db29fc31a4195909a1a5411b899903290f9e66c82a087c3192c2ed432d896a251c55042378e5e287c5258852820726644cb89fb037e0b94538872f0206292c2538a6f00ba1fbc05b870b080e119c23a81910d761bbc05c8237035a26da05bc609141e1d4405b42b9980a29bc4678cef057108ce5b181a7994215f2060c40d0d4501fe4358b4f116e23a4215406194fe10e45c9850306860b0c397806114e60f843ee89cd0daa04fc4cb8999029e042445b81c9035e20940fb89ad138631940c489fc80c329fc02e834305861cbc21c84a714de2d641ae83bf139e216417681a700fe29fc2538b5900ba29bc1df843906ba0bb40d38b411726140c4fb83e700c229c42d482330e1501fe1f681d514fe129c5a0805d08722e4c1a182c30e5e1ffc2d385a90b12062462b80c103ee01fc04e84d1065a27e43c78b1510ae1d043be43ed8a06018453843e194e61f744e686d5029e05f20d3ca6f07ee069c0d681a907c10f9e53f84c90a0a10e4253805d16b20d740308a710b521c2c0ea81f7034e12cc387406194fe0d0c27684ef094e10e45ac8493091e29bc1fb80bb18e2262c1c68087010a315c0c4859302ea28442eb8061038d0f8625980fe85cf0b9c1f743d983c22c2a0bec6f5000e05f21dfc2ef0e250ec653e800b14fe2d4c1bb8b5910b20e5e4e7896b0e5e1f7c19e83970fbe19821cbcc6d07e22ec41c2c8c118650e061f3870f0e250cd62c38a70831721340c543299dea01ba17ec565035d033e6f981dd1c26033a171c7fd0ec903963ef81f10f36039214bc52d11d62d8a146c0a30db103ae31780ea82632224449813080171cbc0054281841207ac395426d8d36029c53e81f70105095e31b8a4b0d9504c66e6813082a30544340424d8eb22a320eecdab01e5074e5b181d30a59038e546847901c5054638e80ac829f1024090857a827329c405d83a1028104c66db88e282371b740f0816681e72edc33540cd94fe1a7c3f1870f06e102be34b80ae814733645b0400b909a002a037cdf305f9002e00587df00de1ee401ec03d14e501be53f800b14e6) (ReplayFast.packedGroup 6 0x38c46458a7118360ae460284b504de18642b889bf184e368c6d58bb71be607742aa863b093a12f41a7852119de233c75f8e971dea37cc6d18cd91a3211dc36c881d1bf6385430b868d0d8e107454b86bd0a360aa455a80a99d021672032ca6f14fe031c1828e311b46306c60284b504de18642b889bf184e37cc53882b903ba155431d849d097a0d3c70382790d12384c71486c7083a29fc0638138801f020c53f8e8114de29c44228c05096a306c13786190ae226fc2aa863b0046309c24e80ed1b4612f4256852119de233c75f88e5060a10e41c587bf16b238c4426800f1b5633645db80d11a3200dc36c881d0c0216440548df31bf6385430b868d0d8e14745008065004629fc538808307162d642498a6f08720b94060884d095a239402e8a4b046e134c46a8a371332265c20a89fb0842116408182390b5a00640c48475013e091a032cef509d21af428d8919191a1f740dc81b1036e00844d484750312208c2a1870503ee01943cd896d0ccd03062568a890a060cf406584150c220112054c84d12c620a4445887a810729f40908df31b6e008c60d8c0514de12d413786190ae226fc61380ed1b462b8c28c862d0aaa18ec24e84bd13a602a44e680f90daa1f742908cef14e23afc53f88e500ba020c53f802301da02a45388b59037206dc21c884d139a1b543ee88e50a060cf40668c6d058e0fc439188b7081e084428b841112da030443a4083991604240a782530b5e0ae42a38dab1b7e23346fd8e150d1a05b44268a4b032a08dc34a89990e1627ec0fb8745010505b60b68e3114de0d0c77a8a71119e306c6028c6d1d0233641f88d1908ee084474b826c82db37cc6db8c1b180a29bc25a826f0c3215c44df8c271b462b8c28c862d0aaa18ec24e84bd13a629c415c8dab1b7e23346fd8e150d1a185c363816c84db1b6447a816f0a2906ce53783f7077e0bb407f40f981521b543ee802301f2322c09080ed139a04240a782530b5e151c53e8e0704f236dc60d8c0514de12d413786190ae226fc6138da315c6155431d849d097a14644e986891be618b47098e2914e20ae46d58dbf119a0974251816d883a04e619e86d50fba3afc53f88e50272140c53f84a7087221344e6833d0fba23945378a1f0996292c0fe840b027e22dc0f688ad073a192c46f896d0fd201243a285d10a0e145c2c28be306a6079a09ccef518da0fc4740821114023a5c476412181521b543ee802311ca03b4426896310522af207cc0a914de29c407c80bb01d229f207cce07015236dc60284b5183629bc13786190ae226fc2aa863b0046309c24e8e310a3219dc5b98df304f20d3c34480ed1b462b8c3168e131c521b1c20e8a7d14fe306c6028a6f096a09bc30c8a711d7e008c5ac84a7037206c40db8da3067a146402e8cd919c6033418a88cd1b7e11f46d540e994fe29bc5ac8357003206e40db80e8819b21344e686d50fba239450f84cb03fa04fc20b88b70a2e10444b681b30183048445640a980ba29bc5398a7f01f236dc0118c1b180a12d413786190ae226fc6138013161202a40608519019a37cc31685550c76127432a89d3191a14846778a71119e3afc4728a7d16a60ddc5ac8da307ba124c2478dab19b23a046df8d1908ee233436c8dfb02de38543468a7114fa129c63884391d2e0d0c53783f70176168c281816d14fa21345388a4b046e1a544cc89fb0b5a006423a813882db3bd4636851509de19444c5891d1225045e426805d149608dc34a8a37133227ec04085ad080e11d413640f99b6e008c60d8c0514de12d413786190ae226fc61380131612030428c80cd1be618b42aa863b093a19544e98a73108a32342908cef14e2233c71881951dea0bf2066c02314de03045398a711456258c45f843310520e02060cdb70046306c6028a6f096a09bc30c8571137e309c0098b090aaa18ec24e865514e632342908cef14e2233c75f8a7f1c0e14644e981170cea368c6d58dbf119a1644709868d0c2e033401180a914e2045c5158a6f14e6239453e8531018103366f9825d04f2128c20e8cd91a3211dc36c816f0dd212845438d1904f2381c4228a6f14e2233c60d8c051d2e3a8c3548613194209ea054cdb70046306c6028a6f096a09bc30c8571137e309c0098b090fde14645388a7307360ebc1f78df30c5a155431d849d0caa274c02e83651b4636ac6df88cd1bf6385434680bb11760fdc07c88d9068629fc1df884d191a148467788cf1d7e239453e8e97094e33647408d1908ee1b640b785151dea132c52582370d2a28dc4cc89fb016e1c2c203816d003202a406643ef945620a44b188bf07031f0c0608a7c86cb29fc5378047092a0fe41b284e300ca0e02060c963105221344728b5306ee1efc1eb80c116ce07a421543af873636dc0118c1b180a29bc25a826f0c3215c44df8c2700262c242aa863b093a195428c89d314e62114646852119de29c44678e31032a10cc77a8df30c5a0bf665082f71b5a36fc4668dfb1c2a185c34686c7083a29f475f8b5302de146c17e439b9b6e008c60d8c0514de12d413786190ae226fc61380131612155431d849d0caa1fbc28c89d314fe29cc646852119de29c44678ebf1c0e045c05d86750832168c6d18dab1b7e23342c88e130d1a185c1cd80230fde29fc5388a6f022e106405d85a300ba29cc1df884d1121)) (q (ReplayFast.packedGroup 6 0x8842178475072d08865778a470c76368c5c78db70cee3bd43b589e703750736538873506aa22b40bfcc6d07e222da067c439109a140c1a583f10afe22dc456407794fa29cc53f8c4314de25ac3df8637087221342488c03096a155464682830ae218ec6d18b8f06ee140c75f8ef51d2e1f7c703827f060a24a411882c1049638c42a189bf002601dc5d88a470caa36ac14d88f5176e03440bf80ce838b1cbc537884d0c6e1f7c2d6847500e229fc5398a7d094e075c537896b0c6e10bc0628166836729fc53e84390a06129c5fb82b5158a2ddc22f8a7108ea1084217833d1311069e53786370fbe19bc4b5884d0bbe07c455f879b048a002c2a6419f9c0e2bbc31d8a47093a19dc1a78ae30c5a384c3458111048223347188dbf005a2e720bfca6f0fbe17b44f18b370a7105ee250816d8dd2058e146816e80530cf4458802882bf0b4c28183210dc104e64be895f12a504c67038130826b0ad4258815f063a186a098c617023e384a096ce070d1209e2090c29f0785047e2c68c630b21005e00f801d002e29bc05d835082371954030834f0d8902be740876b015d045e087864d185504467038dfb0c2e239a057c3c5015d01866db8b0900c1040e6db8ae31be6381c0308dab1c2636fc71483d504ba0d6206bca7104e229bc1a0809b038e0fcc06b80950442088c211880281af29bc538834101ad03e636f85ad08ea141a076cc0505060cdc5b18b9b0a4233bc011845081d336b436840cd8fb227ba060c33908321eaa05bca73008e05fa051ca7d031a07541ec831a80e70fdc039407b939a0c8a039c1fd039a01ea030c5190c59008e1468dac8007000c53e400f949605a42a0400394fe129c001802304b5001e5e98282800729f40078c050046000c53f8b53060a1ffc21c827f07160b9444585a7062e0c4c42c8b59139e2e5c00381771dea182c6f98ca111ca3a5c03087dd00e501865a98da3096a155467785210c8629fc68c8b8f19b208a44df8a47097a0d3c1828e31095a3afc4728a73191a004c422828b066e36ac7408b6100c1001e28183a700ee24a40d5400394fa148460284b50006322c14185710046311c2aa8cef0c860bd424e800f14e61b543ee85a71b6e29fc75f837716a62d6461e8da3139e197c28c89d3026a001c05188e502ee045a051c8590c16273c53987dd0ffe23940394007980a12d417a8db7187a14646f9862d10b210e436a87dd0b4e1ffc4728e070a060cf413c8e130d1238a4003864511ca292c53240079dea13ac74083f1081e084428e8b15082223d42a885d501461b1c2518e310a4630dc00340a39d2e1f2a03ac52119de2d8c67b8925014501ce21c86d5067a31b41f8840f042222dc58a88ad104a25a44af83db138626e41bd87fd14760a92003cdab0261000e53e802311ca003c3ff8a7f0b4e129c1458c05096a32846548845128e148417a8db706ee30f403a8df316a614643168571188e15546778643093a197c1a78b591d02368c42685a90c8a3afc02e8e97000e03346468013066e36ac6df88cd1bf6032c70a868d19b234645b086d902de145477a8235022e1a5451b819f000602dc0d740079d2e301425a800f194232a4422894714fe008c29082f51b6e0ddc61e80751be62d4c28c862d0ae2311c2aa8cef0c86127432f834f16b23a046d189cf08722134253805d0f3a3afc70382791c261a24714851d00e6381c03a8df31b6e148460284b5001e32846548845128e15c40118c470aaa33bc32182f5093a29fc1bb8c3d0cbe0d3c13c868916b23a045a985190c5a384c714851d1b46123c24989cf109a129c58185a90b4e3afc472805d0cf2001c19e879d07d60f74638815f057e046a003c007119a36fc6d58013036203a409686dc80e7306403983d7186e33646d58d191b7e233429184a314023a8c35480c1191a06c40dc81b70b1206240d9407384f238a474088450b4e19143ff88e51c621b1c500807303622d041e78a6511ea292c0d3407384f238a471886c70a323a046d18ca1160616a42d38db70a4233bc4728c8d002636ac6df88cd000e0c542ff8671149623d4618807305ee05ba066c5a70ffe23943ee81b116820f3c3b288230f1a1c141ce40cb9c6205dc19440c184f20cf42818e970a32368c6f98db7180a29bc19b8b610db205bc37484a1152e184c77a827b099630c461781630389001e71886450a46128c00383150d9a292c06540078c8a1ffc7188315143e292c31f870b136a1504003817b13f20302065c63f089103063e281c880eb29f4515800f14fe1ffc01188e50872129c5ac8b53109a2ff44e78963105221ec444811f14fe10e442684a717fa008c472811114de008c4728a7f001e1ffc21c84a7109a2ff45ac84930b4e2d4c4e78baf009220a44b1887b1152140c581833d00ea2a3c2758e071dea301425a8ca1195221144a3852105ea36dc1bb8c3d0ae2311c2aa8cef0c86127432f851913a63a5c7408da31d7e004c6d58dbf06f20dcc1b6808307d60f742c583ad035202745a08788810738c43b184990c8d003e53e800f14fe29c4138806580ba188a007c02300ba020c0768065001e29f2032ca730fba1b544e68109029e094c2d7854714fa328453f8a730fba1b540848c8b087201940608a7f095a292c11b8999132e1c2c4fd81f70e8a1a7c1b740c194de29cc53f80c7060a) (ReplayFast.packedGroup 6 0x2b8c6f9862d1c2638a40af8dab08a20974251855519de14843218b8f0cee274c344851d018a3a0403b82791c0e015c28c8da31b6e346464685f91836048c2b889bf148e2b8c6f9862d1c2638a40af8dab08a209742518a010aaa33bc2908643171e19dc4e986890a3a01545388a73108a3bd400e80bb0832168c74b8ebf16f213a4328817b18220d12062ce31011b3afc18a4077867a29fc539805514fa2d6424783771d7e015c3df8be114e2258c3dd882910f63a5c00e88a917021dac5b38a2b1d021cbc21c8503094e346463681191c6231c405d83d703d20ba460887e080af34646d18c8d0bf2155467785210c862e3c397805514fe29f421c85031dea00747038e8100ae29c460c87ff024615c44df8a47097a01dc6f9827902be0d3c34481dd1c2638a428e8e9711c2063c1e7808d040223d475f83050d922de2046ca7f0872129c562833d14e21ffc32285031dea3afc077407794fe007453e805500ae10e41e08a710ffe29fc32282b50a060cf4636836d0fee1fec2b585610cb2000a02bca730872140c02d8057084210543078447067a044c1ab88b118da01141de84ef07660d9c1578189011a03c42e240559b4629fc53e84390a0632342fc855514e6211477a801d1a32381c50c85331c6201dc74080551be609e466c82290c762e3c08b8db70a32213433b834f0d1203143528c0505062f646718a4702ea306474b867b03423ab4425846f0c9e0a7c4f3810282eb031408b8a7f130e213402a807714fa3364740818d1b4610e42818a73191a007470382711d2e2ab433d81a1121a3ab40a085d5080a0ada0a0c8a9114e2e0458540c59a3232342fc805514fe33641148c1b02462f6452382791c0e37cc6d185550c762e3c08b8db70a3219dc1a786890a6638c450c8ef50a420314081cebf0205045e53f8077021f29f421c823080ab01dc53f85330a4a14ac50c8a7d14e600744138a71021e29c413880bd0682063453f84390a06129c04c8357028201540df884d03f208140ba85f3022d06fe0d583c70675043e04d884d031a140c53f84a7067a223a03bcd191b4632342fc855519de14843218b8f14fe14cc7188ef51c0e09e403b8df3021e36dc28c8677069e1a241328571137e291c571862d1c2638a4363841d1d0228040af81bb9b561144097c25d0d7a049e75f84e8821f01dc53f8a1914fa29cc422801d021e19145bb80e301c23afc74085331c6209e47038df31a32368c64685f90aaa33bc2908643171e09942b889bf148e12f41a786890e9a3bd40af8dab03ba384c71486c7140213a435e825d103a1b6460c8cd90b562d82087ca7d00ee3a046f9833d04f234646d18c8d0bf2155467785210c862e3c53f85331c6228642818a73108a3bd400e8e0714e2306c467804502460ea42b8845f137e30141a28a470a5a279c01184bd03ba0d3c70986891c521d343638a011d7e13a435e825d103a043a070c33d0a06016c21083570c0e011452d8127025e08740e0407784f234646d18c8d0bf2155467785210c862e3c3978a7f0a6638c450c8a73108a3bd400e8e0712c606ec6db88270a3229c460d8677119e048c2b889bf148e2b8c4e986891d7e3a040708e9700ee18dc60283450a5a279c011845102620f543d3816f021f1b6466c803680ef34642fc81230ae226fc5238da30aaa33bc2908643171e36dc28c8677109a38c4535810f00ee2e6c28589bd0d0a085a0ddca7f0a5629f400e81bb056a0cf421c850314e6016c02b842112ba0d5c0228a5b0e920db41b583b3076e13941578189011a03c40df41bb94e2209a078c0f104c210c20d9c42317c5069e522832e8227124c08941a19a3217e42aa82290c762e3c29986451c62286413c8df31dea36dc4c38519102e19dc602834f05061a245ec874d148e1a5c571862d1c2638a43638a011d463ad475f861e82bf2e6c66c8ce2823314646db8da3191a17e42aa852119de190c5c786771dea138466c80130452168428540f98a3236dc6d18c8d0bf215542b8863b171e19dc77a84e119b2004c5ec8a470375038e39787ff04b1033e28c84511c0e274c2c681311c261b1c34586ae818b323460d812319b2338c68c83a315a901de0918b630b5501c6400832480cf273437b86f9079900a619c8419094e063413a809b0c220eb200ec077003a292c53f8a7d00022d4c0d3401d8e5e29fc00e8a4f14fa01dc5a98a6f0cde139c4b58599109a177c19e8c6d07e20c64266850f01c9007653780710e5e29bc53f833d14fa10e42818077094e18dc60184b50aaa1f7c68c81190b5a27cc65086f708ea3afc65480070ae218ec0af8b530a5614942998e310a8a37cc5bb8c1b003a18dc3ef85ad14fe29f44008a6b001611d419e84390a06129c0d9801913e210bc07c802910b217cc2dd80c5034225844b780e2803b322c19b81d315de291c24e80cf1d02007413c8a7d0a063bd453f84a71d2e381c00d804f00ce279c181811b03ce3aac22685ce803b007453e8a6f0c6e17cc40b415f834e01da00ec01d030a11a2067ca7d0872129c562805b0842057a03bc72f038a292c5278a7d14e629fc6218a6f12d61efc31b884d09221f7c0e68d191d0207145258a4f00ee3a5c53e8a73108a300c646828319420cdc5b18a7f14de1f7c4b58c430f7e18dc4268491019e38c428c84b50aaa15c45ac8ebf094e)))) (q (q (ReplayFast.packedGroup 6 0x7404c809b04e20cf453f8a7d031a140c25387dd0e5e0e6403b8611067501162238007003a09c453e818d14fe10e428184a7041a0254234400794fa020c5a9833d00ea1ffc3978a7f14fa020c63683f100861f7421c808d116e1b541088da305d22aa420789cd1d0213c413c8df319b2133c29084a71dea346442681a70bb219146508c05000616b41ae8ebf045e12d45248ca9000e338c0228db70c421b9474b895f033e26f43fe40458872140c25382b504fe0c5c17283a7013a0f440d9804480eb1cbc53f8a7d010631b41f880430fba023445b86d50422368c174840f0f26273474082791be634642908cef19b2133c3218b8f1dea00747038a711836233c1ab80950ab221342ec85c919423014196803714a20bd436c8075097a36b440e834f176e097409886890946147450080af14fe0b9c06240af82de1ba42508126811b29f40418a7f18da0fc439780430579020e19e8d1914fe010c06c8c1b0ab228646508ca90c3215c44df8a47003a29c428085331c621494295852119de29f477a8e07010600ec740808d1be609e42fd8cd919c62e6c32a834f0d1201140308e131c5202bc74b82791c0e37cc718872f0c6e11ac75f811b137a1a140d38217102d02be60280570db236b4228825d1d7e0f52022c5030c1e011404481aa811b010c53f80c71b6e14cc50c86d51d02007406c8a711a32306c2ac8ca1195218642b889bf148e1cbc2808e310a4233bc3ee8ef51c0e33643e3810d189e31ac6718c05155202545cd80570cee194458486d91d7e274c0744083811a29fc2998e311d02286402185011a32036460d8559194232a430c8571137e291c6d184bd010637cc1a78e0704f21a243a68a7d14e20d5c4e6801d119e1494295872f19de140c3ee8ef5008a016c21083b90b9221340448a890dc222a42ec8c0514a20a5c5cd8dab03ba384c71486c7140202bc0f3842100b61aec00c884f026902be64585e5103a04ba046ccd91d0229fc2998e31010609e47038df30a32346402180d91836156450c8ca1195218642b889bf148e368c6db8ae30c5a384c71486c71402140425e834f0d121d3477a8ce3173606ea044c4a703121842041c043139a1b547408a190a02346453f80d9183615646508ca90c3215c44df8a471b4612f400e8a71119e14cc71887dd1dea031c4b18a2b105236dc74b832b0d6e21345718c050b2e231c528829717422e6c2f58dab11ea3afc06740778eb606ac1da818707e2087c3c9840e80af29c44678c1b14a20f0a026cdab08a1010e53f8a7d094e10e4026848100ee29fc53e804d00ae14ac53f8a73092a067400e8b77008501de02b8a7f14e629f4026823c80af29f402b818d009a29fc21c8503003a29c4138809b00760cf42fd80990eb606ac10f8a0d0e5e319c3c983f10bae103c2e087231025015e53f8a7314fa013424a84a7033a10e400e805716ee08f4021852b0901015e53f8a7d009a129c21c80570901010e53f8a73092a067432280e3067a02dc1f880471032010c30d83ff020e175c0de87ff0e5e140c03b8a73008e12540de88190086129c586819d0a0602cc3b1833d016e0dfc3d540779102056c3a4889704160ab40c987230fee230c4b9405794fa29cc0268a7f087227c468c8521191a129c586872f092a01544228cef003a29c466c8b610db20b3477a8c1b02462d8c5cd8dad08a23afc70385f90ae22bbc52381590caa2edc068811f1c261a2c71880471d0204c43638a010e9a13a435e825d039e0be418085250a562d5c361846501f608b4209843680ab306c2d5404d94fe29f421c8c8d0bf2155468c8e071b4601540268e8100ee38c4041805700ee015453f8a7d0872213402687bf0a062e5c5d78153130e029411f40839be609e42238013040a081c66c8dab045218ec5c780b91b6e114428c8677069e1a243a68ebf062a1b1c0988ae3148e09945ec407794fa29fc02a804d02f1015e02680551b4629fc53e8439191a17e42aa8a73003a34647038a7118362d540918db70ae2146431d8b8f0cee3a0402b8e3100ee29fc00e8a7314fa013453880571c6201543df8e8116aa323460d812317c210e42818d1912c62e5c3dd88a917021dac75f8e9701f20cf203bcdf304f2111c1a7801319b21a246d58bd90e9a11445238ae302621b1c04640578872140c25c833f0565013603b87ff14fa29fc53980551d0234646d18c8d0bf2155467785210c862e3c02b8db70a3219dc21c88451dea00747038645130e013402b8077130e29f453f8a7300aa1efc7408d191b4632342fc855519de14843218b8f1b6e146433b8be10e5e3bd400e8e071052258c5cb87b51d7e0ddc19e88a906923a5c0098cd91b5608a42288dbf137e291c57189d30262047c096851d1c26020c4b188290f6a29cc5b38b9714561cbc53f83dd05de0fac1eb8625115a1ddc04488b6810738c40578082809b37cc13c8447067a0d3c344801318da36ac1f88cd908a208a412e89bf148e2b8c0ee81311c2614742518a011d7e0c54274817b1d2e04447558ead1096270c237864f009a38c405d841907ee3aac756846f14fe044c19e87ff0e5e140c2538c711162301c0608651040219a414583bb0a51013660c804d180a0a7a057cb81015d02263f7808880ef3a0403b82791c0e015c28c8da31b6e346464685f91836048c2b889bf148e) (q (ReplayFast.packedGroup 6 0x257c33b8571069e26fc523805502aa0a1403a84511b562e6c5b1885d0d3201dc187408d8ffe1cbc58b8a730fba155a044c3250107288c207407794661f1203aca4f1d2e3afc0038e810195006e5388ca11496293c53f8a7d094e10e403b872f0a42322c2fc85551836048c2b8863b14e2233c00384331be621344c085191b6e292c77a8a4f14922c5c75f8a730fba1b5408481a71c6233bc4df8b7d1b460cc433b834f00361bdc3dc84a9036a3464602800306ea291c296895f00aa2e6c6d584511bf6385430b868d0d8e143454b86bd0a362714039885d156e1a6403a830e80f7293c53f8a7d094e10e403bc4c907320634282875b00d60d7203aca330a6d006e6f985191b6e322c2fc85551836048c2b8863b137e0cc433b834f19de3a5c2908a711dea3afc53989cd0daa00f43f98c050572309c0308dab08a237ec70a86170d1a1b1c2868a970d7a146c4e2807300362ad40cc8e81049101ce53888cf18360bda033ca7d0eaa0ac40d5405f94e2260c08e40598a36385430b868d07a9013e0c281eb135101167408dfb0cfa23642108058808707ec05581c6807f001c5388983023a0364014c3b100050036292852b067a00a404b800c805306ac04482c507061c8c279400d810a00341a384c706f900961f0864512e2234c55f401d99de14842df4015982218dc4e6859912d617640f8855b035e177c134815715f5003e6088384800f29fc53e8439000e00a400a8a7f14fa063428884a7003a19ec0078a1f0daa07f45388a110fba02ac0fd861b038e0a4c20b400f800e009401489870c8a003a012ca7f003a005401f802514fa011421d804f087e00a40038339031a144425380730722115c09f8042809f0ce4016848a808b005453f8a7d004a129c016835c80871b5450f833900e61bd41dc82f0804b29fc53e843914fe001c293801d002a29f42538511008600a433d802514e209c404d80bb008900fe00380290daa00fc3ee81090bc601ea022c419180e04f201fc007005200fc21f86d500f500fe53f8029000e1f7400a8a7d094e007436a853b007e295c32085e28053001c5258028807f14445388271013602ec01f84da808709cc12f403f84ea129c33d853b0926301a014c00714fe29cc00a8a7d005200fc322818d0a2210e4446884d121a0a744ce89870e1a287c28884a70cf6010c23a8271008a01742d385a9014606bc3858508808b0adc450885f10b61e941cf40438a2219ec0c684a700ca11a415b820310be216c48f403f805229fc539801514fa001c19e851114e21fc404d8271031a129c07a8019085e26a42c787ab03c6166c094860d01ad00a600a8a7d005a0ddc01f8a7f07ca0f7c293864514e6005453e84a7087214ec247818d0a22129c014869307560274049805f02d611d42fe81d4807f00540168a7d06ee005400e8a71017609c420c808f013629fc53e8335009e29cc28884a711560ab401f403992da0fdc3864015800e010c3ee8183002900963ee8182802b001c39d80430fba007400a8a4b143e1b5402289cd13e607f453f8a7d004a192c1e68067039615ca012c4a714e2140c0d9833d06ae10e44f9802502d21cf42e883cd14b607dc2348189030a316c1648167049e00e4027833b0162116c36e40559b4636dc28c8976808b11d43a288230c96019a021c0071496005453e8b531a3214846778c8d0bf215543218da3171e001c39d804504ca15c44df8a47097a007453980430c8a038c5bb8c050ffe38c400a8e9714fe211453e8e07031637cc13c834f0d123afc740874d00aa34642908cef0bf215543218da3171e15c44df8a47097a37cc1a78e0704f21a247188e810e9a3afc19e84390a062ddc6028e97108a129c15a8ac509be03840c78c19033633643c68ce30c9e2e6c01b8dab03ba1b64709881d1c52097436386bd14023a8c354861309aa246437440559b6e1464571862d1c26328471483370d8e2d8c5008b9b1d4636ac3548074808b011413c8e071a3229cc4228c8d1836048c021805516c62e6c2fc857115de291c6d18df303ba384c714852119de15543218b8f0caa36ac2ba80d1025a38c4363841d14e2005474b8a7f14fa10e475f83711d02280475186a9105601d6228825d0d7a184c26a816c808b010c00a8a7d000e05c2021c01500862ddc53f8a7d0006140c21c830506ee2ddc3ff8339003a0fdc53f8a7314fa129c32283dd07d6261c071804507260f44135809d0ea61a1c1d2810b121a08241748620808b22c43f888bb007d010e0218339003a37cc68c852119de32342fc85550c86368c5c780151d2e29fc53988451c0e29c460d82e70246146402a8db70ae22d8c33b89bf17360d3c5238dab025a2c24228825d0262128c20e8ebf1d02280475186a9000e287c53f8015003a0ce41fb82e7083229f445880bb14e609e474b8845094e1484677873b1a32381c089822719b22d8436c816f0dd212847448e9f1d6e178423f8b9f10721ab47588eab1d5a194446c8c07138600142bf8669071a1c8c27d404380862a3c003404394e2106400e80bb0b4629fc5398a7d022a005653f8001000f010c3ee8a7f14fa10e419e800700ea2fac0228645034e1b5463683f1081e111c25387ff14ca261c107835d1492017442c8015056d01d602180d9008b29f45388a7f087201145388a7f0a56149402186d5000e) (ReplayFast.packedGroup 6 0x6d40d786cf147e07fc0d58085020a0b2404f84c3054d025e401837c805f016c175802e812b1cbc36a87dd14c2269c207409394fa10e41ff82d3030206ac0428363020a04ec0a58149013e0c7c14a848d061901664af83f5113e158c04987fd151a27645118a330a8e1d8416781ec80a71cbc2b940438e5e069c066807680831cbc53f8a7d0fba069c2b1809313b2151c020884d139a1b5401388ad03da1092020c95f00ed00ce53f843905a6201a012c007109a006c53987dd0daa04240128a730fba1b544e680071302213453f8a7d0872129c019861d121a01040c6850514220ccc00d810914e209c402986f701ea098c02181fb036a01741018b0b147e226c18788610e3e12ec1c34053806629f453f80070872129c30e890d003629cc3ee89cd0daa109c4c0884d008204240d3872f019a208c400876900a60222019c01b000e21341f08a730e5e00cc322807512e100ce539803f119e001c0ca8ef50a42322c2fc801b07a630141418571137e33bc65085550c7610cc6f989810a3236dc75f87dd0daa04244e68e31183614b400e849d0cee0d3c01986f7036a28fc68c8b9b00c2016453987dd0daa27340038981109a006c1f080330f3620cc0208a7f086637cc64585f907a630141418571137e00fc4678c1b0a5a007408486f7036a150468c8b9b00c21edc51f8db70a32155431d849d0cee0d3c0ca8ef50e5e14846778a7d094e069c71886ff009e025c2b68569147614dc35f830f0392094c10585af0b6617a42fb872b0aba07cc3b281c70f26025204bcca1109a260475f8a7300a6229443180ad012d016665a827d00e621bc6d6816f08a2016203ac7ff11a61d7202ccdfd00b1014e44d889d04a616dc0494041914e053c44d4033800e10cc6f98db70a32322c2fc801b07a630141418571137e155431d8a73007e233c60d852d003a127433b834f032a3bd4397852119de328442689811d7e1f7436a8109139a069c71884270fe60ae40308369019a20040a88097032e0f240da81f914e629fc01f8e311d7e006c003843307a630146508cef0a42065477a8df31b6e146464585f9050615c44df85550c76233c60d852d003a127433b834f0fba273436a87f3057201841b48801084e069c39780cd02a2025c01d83ff08ea02042bb8049125e29f421c84a70b96013c03a82d5035600cc0e880530592071c0208104812f18bc74b8df31916368c6d584511bf6385430b83d50a3627140398ab51d02034a049c56301cd01d61ff808506c604140a288968067012453987dd084e1cbc53f8a7d094e001c219884d13020ffc0cb88650792226c3d9890512062434418856301ce1c5458a89d903561e0c2f48085031e0a0408280c9059100c653f8a7d0872132413f81da8037001c019860b0ffe29fc5398a4b007e1cbc29089830036031c6f98ca1149e292458b8c8b0bf215543ee86d5021227340d38a7d00ce10e41bb8b5319de09fc42c8da30c8634642ab8b8f0dee06d4297895f12d630140018283066e1a3c2b88155050a26fc52384bd069e01d439784ad000e1bfc049818913521ca44c880308127216421c872f139a1b543ee85430b9607dc3cd881f10ee16941688917081d01d665a8b63173636ac0ee807501072074146406794fa0e64033407b94e6165c3af403394e229fc00d8a4f14fa10e413f803300cf122404c80668067001c00d8a4f149629fc53e84390a42322c2fc8c1b024615c453888cf14e6031c6f98ca11dea2c5c75f87dd0daa04247188cef137e01ec37b83e9095234646d18c050b06291c25e852d069e2e6c6d581dd0126001c0d38a49109a01ec3dc8a7f003629f421c8a4f07d22c5c53987dd0daa042437b81b506ea257c0198c8b0bf2306c0918571137e34645238a71119e12a4602852d1736368c6d58bb7018e37cc2c184bd069e33bc39789cd0dfe025c4188833162a00d40418764812f1bfc650892914fe031c5278a4b14fa346421c83e9109a3a5c39785211be612b477a8ebf139a1b543ee8e3106de07dc66c879b00ae1db440f8e810db221dc2ce84111d5a267c2074093996a01cc3298dfb1c2a185c34686c70a1a2a5c35e808f8a363364154408389760e72019c72f14e6273436a87dd0c2a165c40f857b17321c940198609132101ee3978b1714e61f742ab8c8b0bf2306c0918571137e29c42908cef1496293c53987dd007a30146138a7f19420ae458b801b14fa2d4c6d18dab176e031c6f985550c76127432a834f000e3a5c77a8a491d7e069c71887f90106001c5398a7f0036031c5388a7d149e1f7401e80030ff2016c64585f91836048c2b889bf180a309c4e686d50fe60ae4397842716a6368c6d58bb71be6155431d849d0caa0d3c74b84ad1492069c499807b0f1e180c013808d920613fa03dc93319de21342908a7314fe006c0638df31942292c77a8a4f1d7e27346458e31115a23d442e807a81070dd44af8077001300244de869900f701cc0544027909a260421c878f00f6229445183250d6228cc013875880f7227c2b186b10cca103c2298a230a6901de39786d50fba1ff454680828037006c3ff8a73149600fc3978521000e10cc6f9884d130214646db8ca1149e292458b8c8b0bf215543ee86d5021227340d38a7d00f62d4c6778da30c86023437b84a9036a3464602800306ea2e3c141833704aa))) (q (q (ReplayFast.packedGroup 6 0x3ea017c0db0bf215c431d8da3137e0cc428c8db70cee001c2198df3069e1cbc2908cef000229f442687bf1d2e21140d38e311a32208c52387df15c6301419b8b63173636ac2288005049209544de86850b7a1daa00ec00714fe000453e8019094e10bc03c8ca101b6002464685f904ca15c431d8a4b149e310c6d189bf066214646db8677086637cc1a78981003e1cbc2908cef1d0221343df8e971d7e3bd45248b17108a069c71889a9031e1d943c786270f161e443c6830f180a0cdc5b1801d15c634645cd8dab08a200141248255137a16f2012c72f14fe129c58b800703ca00940038981149e21343df8c431492069c3c786270f161e443c685a500060c3c3d981430ac60d7c43a40258eca063c5a089a917f5007e65080db001232342fc82650ae218ec0008a4b14fe293c53e8c431b4626fc198852119de3a0442687bf06ee129c74b8ebf1dea292458b8845034e001c23a87ff0ff2075c68c8a711836291c217897b097a01e45b18b9b1b562edc068800503220b9405c80b50276007c46c801b9dea38c466c8b610db216746f988bf08d9001674b8e311b6e11442198dbf0b2237cc037862f1bf6212c4de86850ed61d3470a8617151a0014363895f18662a5c60286bd00e605bc28d4009800229fc5258a4f14fa10e42538b5906ee06c439780090e0a1be437b87b90036063428281d5004a10a200dca4f16b206c40db81b914fe213462184a7139a292458b81a7000e00fc4d4818f0eca189c2d2887710ea207c4b681af0a2e1c8c50740098002293c53e8b59036229fc3ee8009069a098a004c00114fe293c53e8e8116b206c46218da3094e3a5c36a87dd162e2114003803f0032006c3ee8b170aae273453f8a4f000221346218709094e2d640d8803f1352063c0db81b90fba292458b81a7000e11d42a786dd0042017406f8981005e2984004893310ea1adc20883251342269c519805911fa086a004c80f088a0dd428b895f0e4601dc489841b001100be4c087dd14922c5c0d381b50952203c1ba851712be1c8c03b8913084a002200dc7d502fa30142cb85570a42328406d8cef0c8612d465489470ae226fc1988ebf14fe292c77a8a4f1c6211d43ff8021085e34645288db700f21dac5238b630a3210cc33b8b9b1be6006a012c06b095d006e6d58451049100262b187250fe900065398a7f004a0004033803e800329cc53f8025018e37cc64585f9000e006c3ee86d50212002437b83cb1836048c2b889bf00a634645238501007e233c031845f180a14b45cd8655069e000477a81b50a4233bc6508ebf139a38c44c08a3f008229cc3ee86d50212001c00486f7003629fc029872f00c616b44fd881f03fe192c51680bd08be009401f805b14fa12b44e686ff009e00bc2568a7d009e149429586f700b610e439386150b1200ec169818901360c2c242402f805e12b453e80c7000e260437b81b5101e1cbc3ee803b05a61214183800c805f21dc017841105561d940c784bb0b120e740f98552808332d413e807310de36b440e8da301e60102031c007003629cc3ee86d50212002437b81b50f6e26042a04059946620ea029c009194229cc53f8025018e37cc2908c8b0bf215546778643000e006c3ee86d502121bdc1e58c1b024615c44df8a7d08720fa46d18331007e1cf442c84ab180a309c25e834f119e14b40da872f1d7e38c44c0819506260f842a08ef50f361edc40f8d19173636ac0ee802f0dfe32d4021c073103a01066fd8e150c2e1a341ea808e805f29cc4e6861510ee10443b2818f097622341ce85130a6d009e51b88d5014d002653f802514e600fc3ee86d5007a006c302872f125e109c02d8a7d08720024001852b0a4a0da423a87810139002600d8007109a29fc0128a73007e1f744e686d50aee0124017872f125e18143f98427007a016c53e8439018e12b40d380090a5614941b48081019a11d440087810d3e024c0138831162a01044af896d0086144c04f842d0209010e53986d50fe62c540218a730daa1fcc58a860300c6240428f871d0499010e3c180328083243434f85cb0a56260421c83c911062414481882d0f0611040c788490356076426184f5010a07d40f78096804f200442683e1130229cc3ee872f125e181436a8427007a069c0138041126a0162020c84d130229cc3ee89cd0daa15dc02487f3007a29fc1e48041100229cc4e681a711421044192803314e61b5439787dd14461d84519878302c223f428f8758808311d453f8093109a29fc4e6887b104a2c5404a8033831e137a013c84d07c2260453987dd0daa109c01e872f0212069c0da8059147d002600d8a730fba014c400802714e61f7436a801b000e27343f98a7f004a031c53e803f00a620040ca8ef51be6322c2fc803d180a0a0c2b888cf0c0a306c2968aef003a328415c85210aaa33bc321849d0caa0d3c74b8ebf034e38c40198da31b562edc020895f00860022020c00710622c5401f805b109a260439784ad079224140464027800e21344c08a730fba1b5400d84270212028c5398a7f004a031c53e801b000e21341f089810fba273436a85770e5e1fcc213803d095a069c06680330082227c450886108220c941e480271466147c45687590db623f43c140a3836a28fc4af83f5113e158c021409d94fa140c1d086388137172c42683e11302) (ReplayFast.packedGroup 6 0xb3475f84331be6211400d8dfb0105007e646833716c62e6c0ee8023003e285c00ec60b0ffe007200fcc8d1b463bd46f988cf0a4221147188c1b0085007653e84df12120a9200dce9714fa38c42108503056a0e54740809111b2034a009c007000a0f4c60284b5000221146508ca9128e15c44df8d19148e003402d884d086629f42588439000613740098c8d066e2d8c252852119de008c5db8df31b46077428084bd069e3a5c0ca8ef50e5e069c7188ebf16b20ddc74082e506222e0400e8645027200e43ff845d04aa038c00d860b137a1a1446c8a8d02ba28ec0d68a68803b016c039881d008a24a405a40138b0a1f74426872f037206dc0d88021135211d4427818f10461ad43b287010e0a05343c7878d0822152c1ce400d8e5e001c0028981109a0f84009800d14fd004e538811d0c8a285c09c88d300260a24260401394e21ffc30586450e5e069c16e87891476240c47d878d052208943fe88250b9900466028db707cd003600384331be636dc28c80050026140433b834f07a6301425a8001108a328465489470ae226fc68c8a4715ea065477a852119de38c475f80111d7e001c2198df31b6e146400280130a0219dc1a783d3180a12d40008845194232a44a38571137e34645238a7d119e065477a872f0a4233bc71887dd0daa036460d8a5104662e6c030802308a237ec70a86170d1a0f5428d8163094e2bd41ff803b11de0bfc16c800c8023323419b8b631736018401184511bf6385430b868d07aa146c0b180070866146c6468a7d094e233c1e98c050a3236dc3978521108a0ffc02388ef092a0bfc17c8cd917020a8460d8645142e182c3ff80e3067a06f4008850312120a94457401394fe346400384331be636dc28c85211942036c6778643000a0f4c60284b50002211465489470ae226fc53e8c431b460cc433b834f1d7e00640ca8e31148e0154571801d1b6e0f4c60284b5194232a44a38571137e291c57184331be6146429080db19de190c1988677069e065442683e10e5e38c40098a510c8a01d450b401d991a0cdc009ce811d2e3bd46f985191b6e14846778b63173636ac2288dfb00de212c1b0828d093d00264b58c32800b00a465080db001232342fc82650ae218ec0008a7f1d7e292c5278a7d1d2e10e42538c4306ee21346d18e81000a0634282861d1a3201ac4868b8f0062368c64685f904ca3bd471880071b6e14644c084330cee029444d8df300261d6c453834f1b5600ac22881d505ea37ec0f080550ed60bca002c029000e017c53f80050e5e007c003801d0f1600ba00ec005125232840048c8d04ca00045258a7f149e001468c872f003e292458b81a7000e007413b8261005e036c2fc85710c7629fc53e8c431b4626fc1988a47097a14846778e8116b2124c42687bf1d2e3afc42286270f2216946028b97066e37cc5b1834f173636ac5db801b137a00fa017c7650065007665080db0bf215c431d8a7f14fa310c6d189bf0662291c25e805b06ee0b942908cef1d0221343df8b59094e3a5c75f8845085e08ec010818f035206b43b286270b4a30145cb83371be62d8c061834f173623646d58bb70035001665080db001232342fc82650ae218ec0008a4b14fe293c53e8c431b4626fc198872f003e3a0442687bf16b2129c74b80291d7e3bd458b8e31000e36dc012851908662fec33b8df3005e0d3c3d68d19148e0154002818919b226a467181e1035206b45cd804f1b561e2c1098451048601bc3918a3d0cae212c3b5851705d204cc2018874800b001c2198df30002292c53f8a4f14fa310c0048c8d0bf209942b889bf00522c5c5fd802f1a32291c02a87ad1942036c31d8da3066214646db8677069e007c012872f1d022d64249848f06ee129c75f8ef5108a38c40028261009e1e2c1098765029a063c4d481e1035206b402c8e9714fa1ad405a80ed00d601040374005800e10cc6f98001149629fc5278a7d1886002464685f904ca15c44df8029162e2fec0178d19148e01546d18db715c61eb465080db0c760cc428c8677069e006400f80250e5e14846778e8116b221343df84a71d7e3bd45248845034e38c4217801d00f2077c0d481ad000a1e2c1098765029a063c11d805300b3195c12140538bf215c44df8a47119e29fc53e8e8116b2124c2478377094e3a5c4228c050d6a0cdc09580b516c6306c0358b9b008203da027c007086637cc0008a4b14fe293c53e8c43001232342fc82650ae226fc0148b1717f6346452380551b4636dc5718ca101b618ec19885190cee0d3c00c872f0a42007c6778e81109a1efc2538ebf149221140d3804f000e2604290800114fa21343df8845034e1e3c3c6830f06c20804002404f8eca063c4d481e100f20012020cc6902b62362002cda314fa10e46468ef5000a36ac0098446800b10cc74b8e3108a200140378255137a1a142d8876a8053293c014402f800e29fc0008a7d1c6221146508a49149e292c77a8ebf001232341328e9718862d642498e81003e10cc01780db0bf215c431d8da3137e0cc428c8db70cee37cc1a7872f034e09dc1308d191046291c3ec87df00aa301419b8b63173636ac228804100dd00be53f800114fa006400f872f149e3a045258c43094e00241328ebf14922c5c650842f00f200bc3ec8556805f323477a802e808326f4342803f842a)) (q (ReplayFast.packedGroup 6 0x309c02a85191b6e036c3218da3066219dc1a7862f1a32044c42284a718e23a5c1fb80050e5e02040088007036e27cc0dc81b10dee26a4025818901fd0046646897b0046095c008402380023a0475f8845109a368c05d8e9707ee37cc2908cef1dea33646718b9b1b5611446fd8e15001a25ac5d88b61026e09b200fcc1b1d2e36dc6f9852119de1f743ef8c8d0023301400b801101da23646fe851b1c2a185c251851d14021a5c7518eb50bc211fc14c88390d5a3ac474f8e8909423364225401b801e29cc3ee86d502121ffc3978005191627346f985191b6e14846778ca101b6190c6d18c1b0ab232a430c8571137e0cc433b834f0ff2200423a8001109a069c53e80070872129c75f801b1276192c31b87b70346009c68c85790aee0ae46138151009236ac030862f08a237ec70a801f031213642818468803f30141fb8df3119e3a5c77a82ed0e1e021466c873102421dac36c816f0d81006e53987dd0daa04244e6884d0002001c4c08a7d094e0014397801f0dee006c50f8695004e00d40fb870f031226a403d88b7061d006e003801f14e61bdc36a87dd0ff2200442681a713021cbc00d883311361044044401b9be6003c3ff8c1b0ab2328465486190ae226fc68c8a4700aa14646db852119de036c3218da3066219dc1a788cf191629cc3ee86d50212001c002804b180a14b45cd8dab08a237ec70a868d0e5e3afc4e6800114fa129c74b801b006a07dc387818913523a0403d88f50039007e53987dd000a0202007c0010ce90016000853f14fa10e4221800714fa10e400089491272250429f872f000a211c5eb801f000229f42538007087214fc002835d07d60f5c1f18bd7108e25244a2893912822534397800f00020f5c0038bd70e5e28ac4148021972e1f0c5b381e905d1003e010860b0ffe00545ad800f083e1e12010c5191b6e29f421c80010a7e00144238da3094e0d7468c852119de306c2ac85550c862e3c33b8c7116b2124c1f583d707c63a045eb8ebf14963bd44a489390e5e37cc1a78cd9045226fc52380550042129c21c853f06ba0bbc17683d717ae2d644238949148a24e439781b9036e06c44d4818918ca03fc0fb80e50bb2003c012854f144601c2010cc8d0246338c2528dab08a237ec70a868d001a1f7c5ad800f04860fc4391865d051e0df200fc11d17da000c184401d9dea37cc6fd8cd91c2a015c1618514802b1ffc003860b16b2000400181c3071a021462d8189135206a40d686b4801b156466c8229137e291c02a8e15119e3a5c53e872f0a4233bc0008c05002e048436c816f0a2a3aac32888d9180e1e3c33483270719001653e80070002250429f8a73139a007453e80050002129c00384390a7e0d741f18b530ffe29cc3ee86d5021227344a489391282253439788230dee0054001825502aa004c45683bb122500160008a73139a001c4a2893918360bec53e8d1900020fdc00383430a7e129c63880bb14e6273436a87dd0872252452289391492292c4a0894d0e5e328400f800d071e207c5a988f7102a21cc5a38003114a228c2d28049000a1994207818f0e460fc44d487cd020a13ac165835309ea059200fcca100020fdc0038df3191617e40918571137e02ec4678a73139a1b543ee85191b6e29f42538e971d7e292c77a8945129a14fc397852119de346452385830cee0d3c0068b531046368c02a879b03ee18c4507856518b630143918cd9031214b409089a917363a0436c807b00da36ac40e816f033223d46fd80ea803b047400182e0802712fc21a400d9be614646db8c8b0bf2048c2c18677069e15c44df8a470002233c53989cd0daa1f740038a7d1d2e3afc5258ef51292291452489410a7e1cbc2908cef0f721fe401e84270aee1fcc602800305720544030862f001a368c6d584511bf6385430b8cd902421b640b7851b0946107454b84a108962ad4360400d868610e416d873300762194241889b060e24344188125162a08ac10c40058e5e0b8a000ca7f001a043c53f8013000a0034000800707a630145388a310c8a00e438685191b6e30642ac8845194232a44a385711be6285c46b833d11a605dc77a89831c6229f40c684a70a0a10e45568a1119b2243468c801d17b2338c26289e9148e19dc030834f003e11d4050879b1d7e3234010884d0412099c44d839305d100863cc84971b5a11446fd8e150c2e1a341ea851b02de2d4c02388ef092a0b7c431852500d618843ad85a9141a2b74277825900f9007e5388a7d1306019408e401394fe004a00ec33714a232343cd86410545006e4f98a1c802700040068a7d09ee21340038981000a0f4c0b9805d04e2098c0f284a7031a07ec00c83990e5e026428284390c3a19ec50887cf121a0b2415d8203010e226c469841105d2050436984fd0ee61b6c4fd840104b225b407e81ad034a2b0405f806b035500360028007001a004c5388a1714fe001c3978a710039004e53f8007000a0f4c60284b5000221146508ca9128e15c44df8d19148e14040068195086637cc397852119de3afc1668da3097a0d3c00f8007086637cc002850107a6301425a8001108a328465489470ae226fc68c8a47001a0b346d184bd069e004c53e80190962065477a88cf0e5e148467787dd01b2306c528823317360774011801b028e01445c0884f062221c40db8ac08037) (ReplayFast.packedGroup 5 0x653b800314ea0002001ca7f14ea29f425380030872120453b8a6f14fe29e453a8009000d000e53f800514f229bc0018009949e14cc1e9400394ee000c53e8a6f14f21f7c00588e5001a0cf40bf8a7514fa29bc3df8008801729bc005400594ee29e4002400d8bce243a004c84d0011000e53e8003143229e452583ec800729bc001800b94ee29e453a8257000d000e5378a7900060f4c53b8005800e29d2001c0030a6629fa001ca7f06860d2453e400194f229fc000853317be000c0008a7d005a0dc2001c0010a6629f4001800101b9000e00380050016003c538898d0ffe182c515872f000229f42538439001a20a45d180d517c20944001855f07120a1c53887ff0e5e001c16b400d801a003e426800b14fa003c003800110522e8c5eb83f714561cbc45f89630041003e0058a730fba00044e6882914561cbc33a861500fd002e53e8001060a002c5388a7d000210e40068ba317c22f5c32280010686001c538898d0ffe1cbc5fd8a9d0dce000c34886590fbe004c3ca400d8872001c53887ff094e0014397800114e61f741ae8859001e18a431e8003001a1e6c2b9400f94e61f7453887ff0e5e16b2006c34314e226343ff872f1066226c208801304861f94174400b94fa129c002872f000e10e4007884d001a000c31b87df0c6225ac1ad800b0fae03545ad88d305121d92006c00d00020d0c1fb879e801b37cc0078001000e007468c801b000a117c60284b5108a0cb42b889bf148e015428c8db70b0619dc1a780170226368c53e84a718e202ec4678e9707ee1cbc2908ebf16b23a0400886450c9a192c60d802704663bd45cd8cd91b5600dc22886d91bf605bc70a868d0a2a003446c8c8d036e22ea008ca7d003a001c5ac8001108a006c002845f180a0cb468c8113001e260405d84a707ee1cbc12c8a651176005451b80110c16070c152808b0201004653e8019002100566468a7d00023a0475f8df3180a12d42b889bf148e015428c8db70b0619dc1a78da3000e31c44c080bb07ee3bd466c8ce3094a36ac2288dfb1c2a1a3400680151835007600d8001000e0d0c002801d0c961cbc53987dd0daa0424013884d130229f4411879b1066226c208840f07e231b200ec72f14e61f7400285ac803729f425384750ffe006c21781d7002301e46f9800f0002001c4678ca10a42306c2ac8ca90c3215c44df8cef184e015428c8db701b6190c6d183310cee0d3c3178d19108a3a5c002872f1d7e3a0400f80110c9a192c31b8027180a005c2be829711b22e6c026801c802329f40008e81000e2d6475f8df3001e0bbc4678ca105da148460d8559195218642b889bf19de))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 52, ReplayFast.get4 done.1 0] = [0x4600800a000008040000000000000080010009000000410040000000000, 0x4600800a00000804000000000000008001000a000000410040000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4600800a000008040000000000000080010009000000410040000000000, 0x4600800a00000804000000000000008001000a000000410040000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 52
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4600800a000008040000000000000080010009000000410040000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4600800a000008040000000000000080010009000000410040000000000 (by simp)
  refine peel_all [42, 52, 58, 84, 87, 100, 115, 174, 183, 205, 207, 219, 229, 230, 234] 0x4600800a000008040000000000000080010009000000410040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4600800a00000804000000000000008001000a000000410040000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4600800a00000804000000000000008001000a000000410040000000000 (by simp)
  refine peel_all [42, 52, 58, 85, 87, 100, 115, 174, 183, 205, 207, 219, 229, 230, 234] 0x4600800a00000804000000000000008001000a000000410040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
