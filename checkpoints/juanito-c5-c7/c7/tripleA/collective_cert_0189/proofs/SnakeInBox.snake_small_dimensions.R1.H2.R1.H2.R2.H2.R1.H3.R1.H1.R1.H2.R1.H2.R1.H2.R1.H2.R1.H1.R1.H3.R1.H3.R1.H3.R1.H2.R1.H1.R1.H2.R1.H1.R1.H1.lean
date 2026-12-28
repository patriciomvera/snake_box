import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13225442815) (leaf 0x154878))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12e8ac)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x129e4c496)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb8569236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x110e1a268)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x14968b288)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1c23745089d)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x106605262)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1346614c0)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xc3d8023c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11d633270)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf0dda256)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x14b8e6)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x158880))) (.fork (.fork (leaf 0xe218428811) (leaf 0xff5f725e)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd5da4346)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12f65727a)) (leaf 0x2023e47b8d9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xbdd742e6)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13683c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xeadce252)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x153ea053e)) (leaf 0x2023e4788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xb2d5e2ba)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1338b6)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13e6754e8)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xcad8e240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x124641274)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xf55e33c4)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x16fed829e)) (leaf 0x6a0940a805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 36 3 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 40 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x19231c24847)) (.fork (leaf 0x16e27c4c897) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfc5f125c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd3da0246)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x12ce52278)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xbad6e238)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x113e2026a)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe75c7250)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1468dc)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x2023fc7c8f7)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10960b414)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xdc5b1360)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x108175) (leaf 0x13866927e)) (leaf 0x2023f47d87d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc758730c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda19431845) (leaf 0x120e3a272)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xf35df258)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14d8ea)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 19 2 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x13a25446885)) (.fork (leaf 0x1b22644a889) (leaf 0x2bf))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1035ff260)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd85a9248)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x13165b4b4)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x1378be)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xeddd4254)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x13222442809) (leaf 0x157ea854e)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb55632c4)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10de14266)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe0dba24c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x143856)) (leaf 0x1fe3ec778bf)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xce595242)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x13b8c6)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xf7de825a)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x152874)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(prev h 36 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 17 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 1 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13a25442815) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfb5ef25c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd2d9e244)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13c8c8)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xb9d6c2d6)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1358ba)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe5dc4250)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x14c69128a)) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1a2334648c5)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x108609264)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xdb5af35c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13f8ce)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc4d82302)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x11ee36270)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xf1ddc256)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x14c8e8)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1422644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1015fb260)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x124898)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x1306594b0)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xbed7623a)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x117e2826c)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xec5d1254)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x156ea6290)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb3d60234)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10ce12266)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1428d4)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x121892)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x125e44274)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12d8aa)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x173ee02a0)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 36 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 1 1 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0xc21742884d)) (.fork (leaf 0x1ae2644b817) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x12f8ae)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xd4da2342)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x12de54278)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbc571238)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x114e2226a)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe8dca252)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14785e)) (leaf 0x2023f47c8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb0d5a2b2)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10a60d418)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdd5b3364)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13ae6e280)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x120890)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x122e3e272)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf45e13c0)) (leaf 0x1a233c6388f)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x16c6d129c)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 19 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d232454889)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xba15429815) (leaf 0x104e02262)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xd95ab248)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x13365f4bc)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xc1d7c23c)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x11b62f26e)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12b8a6)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x14a8e4)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11b806)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1348b8)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe1dbc24e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x146685286)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x122894)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x128e4a492)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf8dea25a)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x153876)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x15229c14827)) (.fork (leaf 0x16a2744a885) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfadee25c)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd259d244)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12a64d498)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb8d6a2d2)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x111e1c268)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x128820)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x14585a)) (leaf 0x2023fc7e8f9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5b8b3)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x107607262)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdadae24a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x134e624c2)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc458123c)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x11de34466)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xf15db256)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1626bd296)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 12 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ce38c33863)) (.fork (leaf 0x13225c4a889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1005f925e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x12fe584ae)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11d88a)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x116e2626c)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x12a824)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1546a1540)) (leaf 0x2023e4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x11a804)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10c611266)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13f6774ec)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcbd90240)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x124e42482)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0xf5de43c6)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x1508f0)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 40 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xe21a428849)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfcdf225c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xd45a1340)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x12d653278)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xbbd70238)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11462126a)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x15069928c)) (leaf 0x2023f47c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x119882)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x109e0c416)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xdcdb2362)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc8589310)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xea19431845) (leaf 0x121e3c272)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xf3de03be)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1696cb29a)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x19a31446885)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xb215429815) (leaf 0x131832)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x13e8cc)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x11e80c)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x11a62d26e)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xeedd63aa)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x15222442809) (leaf 0x15b6af55c)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb65652c8)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10e615266)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12781e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x145683286)) (leaf 0x1fe3dc6f87f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xcf597242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x128649490)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf85e925a)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x16a25449885) (leaf 0x17a6ed2a4)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 1 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 74 [73, 66, 90] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x16e2644b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfbdf025c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x123816)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x12c651278)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11c808)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11361f26a)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe65c5250)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x14d69328a)) (leaf 0x2023fc7c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x2023e4788e9)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x108e0a412)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xdbdb035e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x13766727e)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc6585308)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11fe38270)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xf25dd3b8)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x165ec4298)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 6 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 18 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 51 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x15229444885)) (.fork (leaf 0x1b22644b889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1025fd260)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd7da8248)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1e21c437869) (leaf 0x130e5a4b2)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbfd7823a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x118e2a26c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xecdd23a2)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1576a754c)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb45612c0)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x10d613266)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe05b924c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x14267d284)) (leaf 0x1fe3ec7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xcd593242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x126e46274)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf75e725a)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x176ee62a2)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(prev h 36 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 29 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 1 2 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 33 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16e27c4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfe5f525e)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd55a3344)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13d84a)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbcd722e2)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11562326a)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe9dcc252)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x18a25446885) (leaf 0x15369f28e)) (leaf 0x2023f4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xb1d5c2b6)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc216424819) (leaf 0x10ae0e41a)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12689c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13be70280)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13a844)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xf4de23c2)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x14f86e)) (leaf 0x3a05406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 39 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(prev h 19 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1422744c895)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105603404)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x133e604be)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc2d7e23c)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11c63126e)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf05d9256)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15eeb6294)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb7567236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10fe18268)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x1448d8)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12964b494)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf95eb3d4)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x13a2644a815) (leaf 0x17def42a6)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 2 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 74 [76, 78, 10] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1c628c31823)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xfa5ed25c)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xd1d9c336)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x12a64d276)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb85692d0)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11161b268)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x149e8c288)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x202384608a1)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x106e06262)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x134e6227c)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc3d802fe)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11de34270)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf0dda3b2)) (leaf 0x1b633c6584b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x161ebc296)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ca38c32863)) (.fork (leaf 0x1422644b895) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xffdf825e)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xd65a5246)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12fe5827a)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x11d80a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11662526c)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xeb5cf252)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x1546a128e)) (leaf 0x2023e4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb355f2bc)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x10be10266)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdedb636a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13ee764ea)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xcb58f240)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x124e42274)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf5de4258)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x1706d929e)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 10 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 40 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 7 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xc216428849)) (.fork (leaf 0x16e2644b887) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfc5f13e0)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd45a1246)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x12ce524a2)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbb56f238)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x113e2043e)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe7dc8250)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14fe9828c)) (leaf 0x2023fc708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x119802)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x109e0c264)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x140850)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc7d8830e)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xda19431825) (leaf 0x12163b272)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x168eca29a)) (leaf 0x2a04c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x15a29446885)) (.fork (leaf 0x1b22644a819) (leaf 0x63e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x103e00260)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xd85a9350)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x13e84c)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc157b2f4)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x119e2c26e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xee5d5254)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x15aeae55a)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xb5d642c6)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10de14426)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe0dba372)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x1438d6)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xced96242)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x128649276)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf7de83ce)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1528f4)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(prev h 11 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 1 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfb5ef3dc)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd2d9e33a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12be50278)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xba56d2d8)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x112e1e26a)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe5dc4386)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x14ce9228a)) (leaf 0x2023fc7c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1f23a46c8c9)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x108e0a264)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdbdb024a)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x136e6627e)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc5d84306)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11f637270)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xf1ddc3b6)) (leaf 0x1ba3346288d)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x1656c3298)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 2 7 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 15 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 18 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(inc h 51 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x13225444885)) (.fork (leaf 0x1b22844c897) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x101dfc260)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xd75a7248)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x130e5a27a)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xbf57723a)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x11862926c)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xecdd2254)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x15226444887) (leaf 0x1576a7290)) (leaf 0x4c018))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb4561234)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10ce12422)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x141e7c284)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xccd92242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x126645274)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf6de625a)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x151872)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 11 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 36 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0xe21b42884d)) (.fork (leaf 0x16e25c49817) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfddf425e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xd55a3246)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x12de544a6)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xbc5712e0)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x114e22442)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe95cb252)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1478de)) (leaf 0x2023f4788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb155b2b4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xb215424819) (leaf 0x10ae0e264)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x12681c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13b66f280)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc958b240)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12363f272)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0xf4de2258)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x16ced229c)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 35 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 7 2 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1ba3344e88d)) (leaf 0x3605c0a013225044018)) (.fork (.fork (leaf 0xea15429845) (leaf 0x105603262)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd95ab354)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x133e6027c)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc257d23c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x11be3026e)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xefdd8256)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x15e6b5294)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11b886)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10f617268)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x144858)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd0599244)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12964b276)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xf8dea3d2)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1538f6)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 11 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 18 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 9 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xe21a418829)) (.fork (leaf 0x1aa2744a885) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfadee3da)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd259d338)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x13c848)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb956b2d4)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13583a)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe55c3250)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x1458da)) (leaf 0x2023fc7e8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe3ec5f8bb)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1328b4)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13f84e)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc4581300)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11e635270)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xf15db3b4)) (leaf 0x1ba3346588d)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14c868)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 21 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 18 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1d638c35863)) (.fork (leaf 0x1b22644b895) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1308b0)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x124818)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0x13065927a)) (leaf 0x2023e4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xbe57523a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11762726c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12a8a4)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1488e0)) (leaf 0x2023c4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x11a884)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10c611420)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x142854)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x121812)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x125643274)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12d82a)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1736df2a0)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 29 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e2644b817) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12f82e)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd4da2246)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12d6534a4)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xbbd702de)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114621440)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1298a2)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x150e9a28c)) (leaf 0x2023f47c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0xb0559232)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10a60d264)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xdd5b324a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13a66d280)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x120810)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12263d272)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xf45e1258)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x340580a012223044010) (leaf 0x14e8ec)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(inc h 0 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1b23244c889)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1318b2)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xd8daa352)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x13365f27c)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11e88c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x11ae2e26e)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x15226448889) (leaf 0x14a864)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb6d662ca)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615428)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12789e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x145e84286)) (leaf 0x1fe3dc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x122814)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x128e4a276)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf85e93d0)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x17aeee2a4)) (leaf 0x3a06c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 11 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 1 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xa213424845)) (.fork (leaf 0x13225c49817) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfbdf03de)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x123896)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x10616d) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11c888)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x11361f43c)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc6250)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14685c)) (leaf 0x2023fc7c8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x2023f47c8f5)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10960b264)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x137e6827e)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xc6d8630a)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x139842)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x14d86a)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 6 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x19231444885)) (.fork (leaf 0x13225c44819) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x102dfe260)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xd7da834e)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x13165b27a)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xc057923a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x13783e)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xed5d3254)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x19226444885) (leaf 0x157ea8290)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb4d622c2)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10d613424)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x142e7e284)) (leaf 0x1fe3ec7b87f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xcdd94242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13b846)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf75e73cc)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1776e72a2)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 11 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 36 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 1 3 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16e25c43817) (leaf 0x18c711620))) (.fork (.fork (leaf 0xe218428849) (leaf 0xfedf625e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xd5da4246)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13d8ca)) (leaf 0x2023e47b8e9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xbd5732e4)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x115623444)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xea5cd252)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x153ea028e)) (leaf 0x2023f4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xb255d2b8)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x133836)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde5b524c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13be704de)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xca58d240)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13a8c4)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf55e3258)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x14f8ee)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 3 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 39 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 7 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1c236450899)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x105e04262)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd9dac356)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x13466127c)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc357f2fc)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1388c0)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf05d93b0)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14b866)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb7d68236)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x110619268)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xd159b244)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x129e4c276)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12e82c)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x17e6f52a6)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 11 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 18 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36ce04880850f5210043d54db1923a24d449b8d9d122d367e6cf8d9911dd367e6cf8c3b11bd367e6cd8d9f119d366e6d78d9b117936be45a88b71b5b36b43d683d30f5d36b602e87a9079e1eba6d4cda51b52268a6d2c9951af2265a6d4cda9130a264a6d4cd711b52260a6b8c9751ae225da6d4cda91b46369c4b8897312b625746d28901124230dc4a98dab928220044a14c37986e24e26d2c95d12b623dc3fe88f89b4f368c6d389069b47368c6cc88f09b47368c61d88e09b47367c6d188d09b53366c6d44d9f9b36367c45f4d9b9b3635b44554d9b9b3635ac6cb8895112e2234447887f10d621943ed88669b5336a46cf8da31b4e366461d8959186e24e44ab8943128222fc46888e111e2241c4908901120623dc47c88ef11be233c45e88b5116e034c22d87ac986f369c6cd8d6d1b3e368c61d8d991b3a30dc6d08905112a247c455893b117e246c468890111c223c26d3cda71b3223ca6d3cda71876238a6d3cda31b4e234a6d1cd9f1b46230a6cfcd9f1ada22b26cfcd9b1b3e226a6cdcd6b1b3622026b5c8791ad621ea6d0c9291b42249a6d4cda91b3230ec6d38da31ada367c49e893f124e24a46ce891f186e241447988e311a6230c45688991b4322343f3888e986f24a449388f70ff623e26cec929124e24343ff890e9b5336a46d18da71b3230ec6b68d9b12462494486890f1b3a22b446188d311c623cc482890711ee23e447888e111a222fc4558c3711022254446888f015a10943d54c3790f230dc43d4d9d9b3e366c44c889b111e2204667887a9b5336a46cc8c3b1b4e368c6b68d9f1b36365c484890b11ee23cc47188d31182230c45a88ad1132226c4468883002e21944354da39ada368c4574d6d914635b44524da99b3236a447a4d9991ce35dc4744da9987636a44724c3b91ae35bc46c4da99b4e36a446a4da79b4e368c46288c7116a22bc4518c3b114936a66d48da7119136a66d48d99116536a66d48d9d114136a66d48da1111536a66d48da510ed36a66188c2f10c5369e6cc8da3116136666ce8d99113d36766d08d9d111136866d28da110e936966178c2d10c1368e6cc8d9f113936666ce8d99110d36766d08d9d10e536866168c2b10bd367e6cc8d9b110936666ce8d9910e136766158c2910b9366e6cc8d9710dd36666148c2710b5365e6138c2510b1364e6c98bee9b2b2fb46c9c7bf17d5361e6c38ada9b23361c56c4d8f9b0e2b5a6c6cd8715a9362e6c38ad29b132b446c3c7b7159d361600488270015360e0048825001536060048823001535fe0028821000d35f6002881f000d35ee002881d000d35e60048803001535de00287f9000d35d600087f3000535ce00087f1000535c600087ef000535be00087ed000535b600087e9000535ae00087e3000535a63e087b90fa1359e3df87b70f9d35963dc87c10f99358e3db87bf0f953586375800a9abf1ba40054d5d8dce002a6adc6e500153566371800a9aaf1b840054d558d7e002a6a9c6bd0015354635d800a9a9f1ae40054d4d8d6e002a6a5c6b500153526359800a9a8f1ac40054d458d5e002a6a1c6ab00153506354800a9a7f1a9c0054d3d80161a940044d3b80161a8c0044d3980161a840044d3780161a7c0044d3580161a740044d338c8a001a698c643000d34be32080069a5b18fc0034d2b8c7a001a694c63b000d349e31c80069a4b184c0034d238c22001a690c60f000d347e30680069a3b182c0034d1b8c12001a68cc605000d345e30180069a2b18040034d138bfe001a688c5fd000d343e00385fb0009343600385f90009342e00385f70009342600385f50009341e00385f30009341600385f10009340e2ee80029a03176c0014cff8bb2000a67ec5d7000533ee24e800a99f3126c0054cf78932002a67ac497001533ce24a800a99e3124c0054cef8922002a676c48f001533ae23e800299d30fac0034ce787d2001a672c3e7000d338e1f2800699c30f8c0034cdf87c2001a66ec3df000d336e1ee800699b30f6c0034cd787b2001a66ac3d50005334e1e0800299a30ea40014ccf874e000a666c3010011332e17f800899930bf40044cc785f60022662c2f90011330e17b800899830bd40044cbf85ce002265ec2e5001132ee171800899730b840044cb785be002265ac2dd001132ce16d800899630b5c0044caf85aa0022656c2d3001132ae168800899530b3c0044ca7859a0022652c0090596002a651c0090592002a650c2750009327e1398004993b09c40024c9b84de001264cc26d0009325e1358004992b09a40024c9384ce0012648c2650009323e1278004991b09340024c8b84960012644c2490009321e1238004990b09140024c8384860012640c241000931fe11f800498fb08ec0024c7b8472001263cc237000931de11a800498eb08cc0024c7384620012638c005045e001a637c005045a001a636c0050456001a635c0050452001a634c005044e001a633c005044a001a632c2110001318e097800098c303cc0044c5f81e2002262ec0ef0011316e076800898b303ac0044c5781d2002262ac0e70001314e072800098a301cc0024c4f80e20012626c06f0009312e0368004989301ac0024c4780d20012622c0670009310e03280049883018c0024c3f8002017c0014c3d809a000261dc04b000130e60248000986f00b40004c358056) (ReplayFast.packedGroup 6 0x1eac1dc863108753c4678887b09ef302246b14f778e7a0dac3e24f758f861b5c72587309ee7081c3de4f719ed21f646ee4f6f9ed63db639887c29ed7392c3e14f698f52310c62680209ecf03843d64f6588861eaa7b1cc731e8d3d8663d8c971886358a7afc7b11ea614440a587b29ebb1f0c3198f369eb71ca43e14f59853e38a27abc5eb0f793d563d580b50fae02da7a9c17f0f613d4625687ae9e9f1ec46228c4102fd3d363d78f4b895a13e27a4c1930f653d1e3de81d104093d166d68f0e9e870eb426e4f418f8a1e3c38785750f013cfe3de82151e7b07141024f3b8f7a081c40c820a9e731eb423b883108e93cde3e186d50e513cd606b87ac9e671ef46ae85d49e6312ac28685249e5f02cc3d54f2d833e06640d087c50f661cec3c04f2b8f8a1cec2b687890f013ca60f587ba9e4f1eb423b883b08f13c9637986ef1ad13c8e0be87b09e431bdc37c8d689cb712fc72d4f1f87860f143e44f1d8f5e0f4427c4f1b8f6a1e9c2c54f19891206ea78bc19b03753c5637a86f11ad13c4e10b833c9e23141c3d94f0f89f21eba72ec7b11cba150a786c7af09da13ea785c7c30e021e5c3944f098c663c1e13187ba9e0b05ec3d84f038f861e2c6e84dcf8f861e346e74f018f1a1e843e28ed306893bfe3d487df00461ea277ec7011df7198c3ae4eef9dde2dd2776ceed17853be67778b769def3bbc5bc4ef59dda2f12779c7ad0c963bc622584749ddf2dc46be8b729ddb2efc6c18bc09dd71ec40cf817a9dd31ebc1838d6709f6360c742c4ed1d093b9e14d827905853b960cf87b1033e066c0d387b30a0e150274dce9b17113b8e74d8b8a9dc33a6c5c64edf97320a9c5cd4edd97ba0c6c5ef4edb8f861e6476b87289db30a1411e4ed78e021c0c0ae4d198f5a11c423a8d1919b2359276acd8105b13b4e18a83111acd3b462b685929d9f157c3d94ecd87e6102c6b24ecb83061ec2764c4f90f5d3b1e0f987ba9d231f141c88e91062a359a762c44d01a21eca75dc6db0dbe3aec3dd4ec38f6a12142c54ec1868a201c1a04ebf84320b0275ec7b509121e942c54ebb842e3ae60f887ba9d6f13e43d74eb58db61b7c759c1ef0f753ac612d82551ac53abe2b385929d5b09743dd4eab9c461ca46a386cb1ad13aa612c82531ac53a9e3da878f1d4b15d42c94ea38f8a31fc64183949ba71f0c3cc8dd29d4313f43d74e9f8992043c3d84e9d8c92194c6b24e9b970a35fc5c34e99894a138a74bc48d0b153a560cf81c09d2706d43da4e918722331c1ca4e8f8e5e1f0a746c30b04093a2e32b875c9d13193c32f8d649a47349420a8d230f62067c743c77f0f893a162738d689d0718b473f4e818e5a21443944e7f8c6218dc3dd8e7d843e0af273dc055009e1f1a73ccc411ce231ec15e4e5f8336066472f86d11cf132ee65d8d669cf31f143d8870f0f0a1c043984e778796173273ac6270c363592739c037076a1ea272ac6171ca939c615f82bd191632446b14e5f833a06640cd8e5e9cab1f143c286231ca939be10f833d057a0df43ae4e6d843e0afa735ccc519960d0a734c2c31ccf206415f4e658686206c19f4e639a463592713c7370dde1e0272fc7c50f0a1c043d8870f0e62397c3c08e271ab61ebc25685009cc319ac6b24e5f8f621c3c38087850e621cdc713ce270d8e35a272ece271cb7131c6b44e5981021eb272bc41b0a8139566b2866b1ca71ce43bf4e518d8e1b446b44e4f833206b46ef4e4d8f6a04d40da4e4b8e321c443d883590f893926040815c9c8f0af4722c28d05121eb4721c3d10f79390638087649c7f1eac0198e3d810e02ca71dc4b1094235a271cc3b909be137467684b11ad138de14582c09c6b123424487ab0f5a016c03f80d69c670d8c3a587c49c6318bc316862b0166010c3dd4e2f872e1f12716cd831acd38ae1ff843a9c530e543e24e278f6212fc28485429c4b162c3da4e238f861cbc426872c9c4307d43dd4e1f984630ca6dbcdb716a138766db8b4e9c3736dc5a64e199b6e2d2a61bcc371449385e61b8a229c2b30dc5104e13986e287a708cc371439383e61b8a1a9b5336a44da4da59b4a2682706cda5133d382e6d2899c9c1336944cd4e079b4a26626b8cd71130138166b8897e9c0735c44be4e019ae225ea6ffcd7112f1369e6d3896e9bfb369c4b64da39b4625426fdcda3129d367e6cf89189bf3367c48b4db59b6a23f26fbcdb511f536666cc88ec9beb36644754c3b987623726f9cc3b11b5366e6cd88cc9b5f36bc45d4df19b5e22e26b6cd6d115137be6b688a69ad735ac43f4ded9ad621f26cbcd9710d937ae6cb886a9bd3309442b4de78f6e07626f2c7b703ad378e3e2831506a60e5a6f0c7c5053e0e541c98c8306460b126efc5930f69377601487a89bb706043d84dd9833206026ebc7bf0f861c0c1a74dd59b66023c21d83af0f51374e38087289ba31f0c6e7c70f0e5537360dd87b49b970af463f82c09b9313042658d689b8f1eec0e2821503d537160e281ea9b87196c3ae4dc18e021c0c0b14dbf8e761d826dec09f006202f26ddc313062e359a6dcc08102c536de5a38d75169130de50b8d731431369e6d189551b4e30da6d8c0a5014e1ec46b184211af635926d1cd9f1b4636c26d3cda31b4e24826cfcdb51b3e23fa6d1cd9f1b46240a6dac8f711f236ce6d987ad07fa10243d5808b0f51)) (q (ReplayFast.packedGroup 6 0x6d283ac7ab090e10ec7c8907387f63f72838c7ab0876110c30f862919be35926fec7ad1f8a03746d3c0cd1ac537ae12e8f2e9b2f04ec0a387b10e1e36be72d85429adb05740b280791f7635c67da87c49b4336844984da99b5236966d28d71130a26426d0cda11b3a37e44994da19b4235ac4498d6d1b5e366c61d8d991b6a36744894d6b9ad6365c6f4885510a637ac43287d510cd35c66b88da71bf6250c4a08dfd12b620044ae506fa0de1ecc83887b515620674557506fa0de1f145588581155d41c65588f97155d41be5588f93155d41b65b38d7b16d141ae83587ad17220a445c7506b9722199c5c75069976e36045dc50679792405c5e35065979e36145e850619812302c83090638e8a1eca830cc0b1eee302282fc7c317e21c0c5f9505d97f23dac5fd505b8276058a82cc6db1f7d415e14682910ec141566b38ed305d60cfa829c14302bd3f567698e2ea07f1eb406d80d70fee0af41608dcb18ee3f6664e8d62a0a3088c10c821f20a23f643d45051a0a21f0c10f87bb0c6640fc36d8728a07f40fc7ea87c304321ef46af8765205e1eb40478ed69c97392c3878e28a07f414415b903f0f5a023c08380d71b5a3ada826cadd0b3e2b7a81fcd61044608643d787bd07a2198c7e74fd58eb63f52828d0510f5d40e604e809f0f8d41466b082230432087c3dd905120721ea48238d5f0f7a40bc1a68fd109da0f443d98fcf051e193c161903f06961f0c36d87291eda18c473a87ab1aee021c7da87c50e1e1ec409d8167020e13e281fd05104321ef41e8903e9fa712b426e4ff58e2e3a3a828c7ad208e1f0c10f87bb0432088c7e88d5b1ac2357c3818fd50eca41441488ff506960b0c64e8fb51ac60a846458c891f963f4c3d787b109da1ecc09d81ad1ea5411e3e1821f0f7608643de82231fa2356c6b08d5f208e41347ea90530f5a0a441618ff5193a3f643d4808f01ae1ebc6d684ed0ba61ecc2cf90550b32406c3d88fb51ac60a847e95055811e04ec0b14fd98f76358482087aea0a7414c7eac2190f7a088c6b08d5f1f9e3f543b08dad0f521ebc1e88e451fb21eb2829c2190cc61ef2826c2190f7a413433190518f5a0a4482787b309da1eba827cc7118de31ac7f6504d84321ef41118d611abe3f3c7ea87611b5a1ea403e87af07a2391406b87aca0971ec46458c8902f141260dc87b4a07f1ebc25684f8a08f357c3e182190f7a1c043b486630cca411c79a8dad207e1eba823cd610446086410f87bb0f5a1ebc820808f0f5141162a087b0a0873d2c3d750418f7a16741e685d2a07f12b427c503d83721ed281dc7ad1b5a0f3479a807f0f5140e63de83cb0b3a174a81bcd7f1ac940d6285814b0f613fd63d687bd01b603746d687dd1fe940ce60d8c1ca06312143d5502f8cc61d82816c1950f6540ae6278d62a05310fc3d5500b8f5602048054f5784363d5a813c25f1eb5408e14e90250126408a812c15d02ce0d2c09f8d62a04701ec7f08d63053a3f2a810c07b01ba313c0af501f8f621c742158540a00b40143e2501d921a105c4874cb3868232cc19e501b812a08f280cc9b7099226e280bc2f30f861b743dd50158fba036a809c7bd0ba221242e7501184f60a1c6b1500f85423fa2806c25d2017010c7975009873e1ea2803c19b033206743e287b1200b1c3c7fd50039ed63fea800c1ed0fb238827ffcd6d1b5d3ff60a2815e9ff71e043e24ff995ba16b456f4ff795de2bc40ef81e70f8d3fd62e9859d0f513fce3d687b31f4e3fb41b3818e9fe304ec0b34fed8f5a3e9c7f64fef8f5a095c7eb8fed9ac601ec06e4feb9fce09e41428fb51ac63fa612882be9fcf0b0415e82571f693f567ea8fce9fcb087c7eb82bc9fc71ecc7d38d63028a063a7f0c07b01263ed27efc7ad1e6a036c0498fa69fbb103420a8d649fa3357c34c868d1fa21d827edc05b1fb3023c79a4fd784a2095c7d34fcd8f061f127e8c7af1ac21a3434b8fd11f9e0a247e68e350f5212bc27c4fcd9ab61a646af86850f5e13b43d987b51f9a06ea7e8cfd10f5d3f563de88350ba93f466d684ed1c8a1ecc7e887ad1e6a3f5424680810f553f5634286991ab6357c3da8fcd03753f4e3e2870f0f053f4624487b50d0a1a646ad8d5f0f5e13b43d98fcd03761ed27e7c5d10f793f360cd819d1f971df43e24fc99e6a3f1e04787a89f8b1eb403d80c501b93e4621e87aa9f2f3e5c7c84fc39b66021c04787ab1ef63f0624287ac9f7f12bc1d984dc9f7b1ef410487df041d3eee2b685750f663ee609d87b09c870c2c72184f89f6f025403e8fb585360a7c6b14fb38a861ec27d8c1c10b253de67bc87aa9f5f1eac7c78ea91ef33de405180b49f5b01e40b14fab87721b6c26e4fa9851a03727d3c0c30192358a7d2c7c30c5a392c3974fa38bca1b0c37d4fa18f66064462781949f3f042c0848d669ef31eac7aa8f2f0fea3de27cec7bd064a3b4c65782049f3704ec0b24f998b7216fc3e44f97835a15bc3d94f95890a0a3479a4f93834e06c43da8f918aee1ec27c7c7ab013201dc05d4f8d8e761e147204f8b8f6a067c0db4f89836a1ed27c3c79d0eb9375e13b829b05893b160678ec51ac5379e3dd87a90b4e31f46f38dd703ba0c841a84f858f520e9441783a09f071ec40a581809f0308143de4cbf8f52009475c8c5f197e359a7bfc1111acd3df623c87ac9ef7) (ReplayFast.packedGroup 6 0x3bb287ecbb521f941a65d99068a207440c87f5105a20a4402836d06d20d5440e8818ee0a20b4414771506da0da3a6a881d103170544168828b80a0db41b45bf5103a2063bda882d1051df141b68368eeea2072d94881510596c64412836cb6120d936265608d88a217442c87a510da21a441a887d10f22114486890911ca247448c837511ba2362a2c88f512594c6449261bcc3721ed385e70b91169c2b385488c4e139c2644aa708ce11225944be8978a031c1d381e4c38e069bff257c6ff4d9b9b3636d26f9cdf31bed366e6cd8d989be737cc6fa4d9b9b3630ea6f9cdf3119637c44488dee9bdb37b46f488689eef3ddc83151f584be43243dd51f3983e308470f50238542408a7d8cfb123253fbe1288fee9dd30c0c77450df82de437a7cec32f1f393a660218e98a1c312ec8704fa99f521eb2755ceab0f8537560408dd4a2af0c2c8ab503b87a240ea80dcd7b20353f261e88fc89bcf12b43d750b3833642ca868c3b921a13abe75787b49d2f3a5c3da4ed99af63b62840d0810f59420e84187ac995f32bc6f351f18b261ed28f7cf170f693bfe77f8ddca3db065c3d951eb83221eca8f4c3910f89479e2b187b2a3cb16443da51e38a021eba8f0c4ff0f5d477e27d87aea3bb13f43d751db8b2a1ed28ecc58f0f69475e2c687b4a3ab156c3d951d38aba1eca8e8c20b0f79473e0f687baa39b1dec3e251cb8ef21f128e4c4770f59471e01287a8a38b00843d451c38a7a1ec28e0c72b0f8546fe39987c2a37b15843d951bb8a8a1ec28dcc5430f6146de29f87b0a36b11cc3d651b39afe191a8d8c5cf0f7946be6c286eca35b35e424f4db1813636c28d5cd7d0c2946a62da87baa34f0e4c3e251a5831e1eca8d1c38f0f8946861cc87c4a33f174c3de519d8b6e1eea8cdcd810d59466605b87aa9adf35bc0305197836e1ed28cac1bf0f69464e0de87b49d033a043e151918e5a1f0a8c7c1b50f6946360dd87b4a317140c3d7518988ea1eb28c3c4710f5946161d287a8a3070e8c3d4518181b61eb28bfc0b50f5545f605c87aaa2f702ec3d5517988761eaa8bbc0dd0f5945d606f87aca2e735ec11e5171841e1ef28b7c20d0f7945b606c87aca2d711043d55169804e1ea28b3c01f0f5145966b783d6a2c716cc3dd51618b621eea8afc7ad0cb645762448476a2b7050428b87b0a2b31ecc6798cf50ac1455e144837ea2ab1ed42448590a2a7086419e5151808a0ec43d5514f8d963db28a6c5cd0f79452e3d58087006a02ca8a4c5ed0df538ce7bb8e330f65451e3cb87010eb9451636986c91ad1450e04c80a31ac545066bd86069b8b085c01a8dc4a27f06640cf87b30e761f1289ecc9119323ef289dc199033e1ecc6df87c4a2731c0c3cb8dc29ae735cc09851378f36370a89ac2892267086415e5131868a3b0480b8f429ad735ac449512f944e28a2896ca27145544ae5138a2ca25329e453e512794f229fa892ca7914f5448e5508aa4a2432a84553511f95422a8a837d06f156944768378ab6a23741bc559506da0da2daa835d06b172541a68348bbaa0cf419c5e55065a0ca2f4a82fd05f17e9417682e8bfca0c341846065119944e28ba88bca271461445653c8a80a22729e4541511194f22a12887caa1155144365508aaaa2172a845565109a0de2ae2883d06f157544168368b6ca20741b45b75101a0d62e5287fd06b172d43f68348bbca1f7419c5e650f9a0ca2f5287bca27146543d68378abca1e741846074da59b4a26ca878d05f17ed43be82e8bfe9b5336a44e650ed8f661c2c2b68d6909da1572875c4f109d235a2874c0f501fa359a873c219058d320e3d58c8f190602da74cc035008e3a643d450e58f8618b439750e3863a0c7c6b350e18b4a1ab286fc7b3014605cc86ecfa70325436e1a68728a1b31eb414080c901b9435e0ae834d0e5143560498162a1a712d43d44d1d8f8a346c68e877ea1a31eac1d983bf0f52433e03f8f2ea19b137c67684dca19318d413087aaa18f1b5c26e50a9a152431c86450cb9cbe1eca864c7ad0f561ebc1b8837501023cd48438dad20f5431e3e183750c5a18dc73e50a58f5e41ec27e8cef21493f263d68dad079a3f2285dcdb3217543163288fdca1870eb43d450c1876e0eac3e450bf8f56137c2978442a17b1c3c3e250bb8a42041c0ae50b99a9e35a285bc19f0f8942be0468d629bb337643d850a9843e42a285ac199037942c636b86df067942a63e18375215218b431b82bca0a703e482950a98f5e1f0c3d5826321521ea41e48375057a1e5c32d8829216242d46d990aea16b185c311847108e619fc78c90910f660d84859c199033a1f143d8870f0efd42be4148375057a196c2578797215e1eaa858c4af0f2e1eac04090af816638c41da90ab0ed142b626e84e30d8e33cc6b450ab8e4a1372854c7ab04c600d40438f2ea14f112c76750a59ab635a2851c7c506c21eca850ccdd1d9d427e3d88515081a150284ec7af095e0f2483d509b810202ca84ccdad20f5425e03d8d62a12b31246b15093838a1ef2848c44508963592847c57d0f6142366d683c907a23cfc3d4508b8342160c3d850898f6235a472d85190a85421e25984ad02b942163de827f1f7a07dc0fd87c6a107325465080dea103324464e80dea0ff0d7c1ca507d8f52007c3e98024a0f713e43d750798f5e139c28050778912))) (q (q (ReplayFast.packedGroup 6 0x40241e687aea473428c6ef523799f235a2876c7bb0f861b148e08d5122c53f162cd919aa42f485c3e152299f921ef2919c7af246648a424287ad051a0c2c3de8fc920f544c65cc920f17353cc65ef8f2117b948c61e684f8a46712143d6922924661f0c91887a3091a12143d6828d0e023d7c3dd87af245248b43de8215207e36b47645231890a1eb4146922924621ea40478f351b5a41ea6a3cf5b1a8e3a3a918c48d090a1eb414687c31d061ebc38092310f6648a471983ff1e6244c43dd87990f8612143d6828d0e020ffc7988e831eb63a3c6a386cf1ad213b48f151318f86488410f8c9b22620af46e5838104ae1f146b1878f1d023f1474786d121d948d61c087c4a45f35a4792922ea4671ea47a292329ebf1f0c3188f36a4631ebc24684850f5a0a343e1870106c21f143cc836706ca48a47418e8f1ed61c3c3d88e4f24621ea47af9233811e3e527afcdad20f53e0e10f87baa4631ec43d6828d1d060ffc292813b24621eec1d790591f063d7c7cf80fd069205a40408093205202ac7f65231843e3fbc15e522f8e163fea916c3cd1e1d483e33b920ea457323c7655229895a1eba913c1d31da9487e12b8d62a3ff47fc3e15219851a0d843e28f2524323f5c90f52259e6e1eea911c1c922e5488616188130581487e10f82bc9f53073476a5015890a1eb414690151f5148762b6921b8f1e377a8ffc6d50c6247fc7d152198f761b542f286faa1f31eec31887bb0b3a1b541d790f8a42f1c2c36291c0a42b1b14909c715232148462768d68a41f19d46b2520d8f5a0a3410f903ea417326c6b1520998ee358a903cb1f0b7a2c726f8cb0115fa30ec6f85205843e0bc419e52038e161cd26f8cb1516222cac593911f20de2d6c5ac8df11c1e2eac88c52019a2a3592851c5670aea428a8ffcd4b238147f61ae836523f71f142b687b2a3f30d041c082c0a3ef086481f4d299972359a8cfd14d233e34446948d649b3700e43d450f98bca45828a8c03b22a21ea2704c61f1ac943ee31787c2a0cf2c2c5924ef596162c82880cae315e536265718af89df33be46c4511ba2363622893ca4b224d44965259124a25f44bc51d506b93a627b2884c9d313e537ce4d589bc9c0f26ac4e150f1a1e2381a6ffcdff1c0d362e6c58df322123be677c8ee19dc241ac8808ef520ce43ec832d0651c1243c487c50e18d9a43827d4c4851f5139fe3168e7ea1e3368487850b5a16a1ed26b5cd6b1b3537be6b58dee9b3f35ac6cf4de99ad637a26c5cd6b1b1537ce6b58df2a21335ac8844ef99ad63be2770cd6b1dc141ae6b5906aa20335ac8804ef59ad63bd2833cd6b20cd43ee6b590faa0cb35ac8324e099ad6382287ccd6b21f143c66b590f09fff35ac7ff505d9ad641726d0cd6b1b41418e6b590629bf335ac6fc4da386b6076a6cfcd9f1b4537a66cf894aa0c7367c8314df99bf237a26f7cdf91bdd3ffe7ff8946a0bb41744a34d9b9b36251a831cfff129937a682e894c9bdf366c4a64da19b363682895d12b182d43ce8798c149b6b44ac60a4d9397c6364a87ed0fd17b5446688c8bdaa207440c6da5117a22e36d26f8d103174536de5988db6a1ef2cc487b4c3b965e43da6facb05163136665818b18a2172c1458d4d879b0e2bb2888d1112215441e88891069def3bdc8834df7948a296a82fca4514b930de4fe8c369b5336a44f24e059b52278a6fdcdfb1c09368e6d1905e9fff3ffc4964d9b9b3624b282ecd9b20b944b660c8c1c9bdb219c6f650ef90ce43ba834d06917b14416882912c9b6b44145d24e0fa20a2e7a836d06d173944b68368ba09b37366c4894d9f9b36367a7ffcd9b1ffd43ce60390f2a25730148795061980641826c9cbe91b2536565f38d94a1fb2ec487e5119975e43f2881cb5f2205445e5ae91029b6f2d146db50f7968636da70ecb411c39447e59f8e1c9c372cf470d506f9676386a70ccb391c31447659b8e189b17362c57a4df39be62b926c5cdf315c1361e5668d869b232b2c6c84d8f9592363a6c6cac71b1944268848d8a9b132b0c6c54df39be63622884cdf31589442e54f910aa20f2a74885510d9536443287aca992219443e54b910e9ddf2a54887512195264482891ca9122413be677c9122a2372a348914df39be6446a77ccdf3151d444653b91109def29d4888511394e6444a74dca712225445653791149dc729b488a512794d6449a894ca69224d3b867709128a24b29948944df39be64492770ca671be737cc524506b949a37ce6f98a38a20337cc51e4c37942a30da70bca131c2d43fe5088e169c2b283c70a4eed941a3852709ca0b1c2538465048e129deb3bd4708512f940a38426f9cdf3225d3bd65038df39be627aa833c9ef1be737cc4e850fb93aa37ce6f989baa0cb26fc6f9cdf3135138266f989ac9c1b263c7064e0b931a382a87cd0f91c11381e4c48e089be737cc70350f99be6262a702c96b1c09417e4b48e049c07259c7014e0192ca380a878d0f11c0137fe4b08e009be737cc6ff50f192c637ce6f989449b4337cc4a44d9f9b3e36826fccdf91b4137ce6f9892aa0bb24bc6f9cdf312213ffe6f989149ad735ac7ff4e1f9842387a6f6c8531bd943be42a8dec9b27364c8774d959b2a41726c9cd9321e136566ca905ea1fb43f487c5069a0d2419287ed0fd21f541a68349066a1fb43f477a5069a0d2) (ReplayFast.packedGroup 6 0x1c5c959ce85256635a296cc7b11cb61f0c8dc91c30a2a144c6b28d691a3e4b5e36391c0a5a71ecc3e1876125a6194438a87171aca3a1428a91bca5ab42448e952378f621f0c38086ff0dfa1c0c3e2908b0e1e4b4c39d87370e721ecc72d8d972372470c6e0816519c6021c2598d650f52347c1e491c123be1b1c91b52d38f861d84817865b0f7a086415e92d19e12097495f91c0a2771ed43e186fd0e0644fc0cc819f0f661f1489d902f0cb61ef410c82bd1e12097484e87bb0f52485c043908724214b3e3d587c30e061eb40408f35210e36b483d52cd80b61ef2960c7af25824632965cec51e914b0696087c30f564b2c36d87bb1b8649d412e82bca5971f0c3d58f5b1e12370c3ae82bd0cc64b2610c87bca58f33e48dc52c59d0a474a960c7ab0f6a1f0c3d680811e6a36b4960819f1f26066c3d887b3243a1d948ee907b0aaa12c471d92c39cb6395638a91b8a58336b43d580810f861f1484592c10f621c3c7b68e8f0db63c243dd91991e5e452c73e8e730f5239542578cdd083646146749044a58344fc3b252bf8db61eea95ed08b0f894aee72d9284a5732c7c0fe8b1ca56f096c93452b587e2101c6b252b38f6642446b2851d23cd4ac66448f52a55f1f1476791d319f248ba71ec7ab250a137c3d48e731c794ab63e187c50f621c3c7478f6d1caa19fc36386d1255a3a1a951c7c5088a4a8c84852ad8e6e4222955d2a31ac9398e6978e62a01b40343d552a98b3a4532953c6630f794a963d5825d20154a8e730870d1d0d4a866b19143027e3d4a94fc6170c46424294ec1410276475294dc14102763b3a94ccbdf21c62f7294bd1731ac54a563e287c30e1a347474752938f5a359484883f11ef9395e28d8e56a5231f140cd87b2a51f1eac8cc87e522f54a363d580a304aa4662945d0910f66359409d84471e914a2622784471ac94a1e01887c6a50b138441684dea507384451f5281a386338c8dc527f95ba071c56f527d9f26463293dc7b11a661cdc6b28e5b19be46da93cc7410ec949d636d8f8299bb337493a5277810e1ea293accd7208943b68e08d510f7643b442491a8a4e71eb47d39176a4e31ec47ee8d650a2a46ea937c56d1f761ecc0d68ddaa4db04d40e0526b89ea13cc6b45269838645ca800d0010f75430e04090c2a4cf1eb41e4926587ee461a640ceb919023ca2931c7bb07920f443d487bd24c300e46e3525f93d243ac4f3525d8f76085c7944c418f620d9c09d8f9b02ce0d241a58f9f1d96376c6208c8f1ac5496e17887baa49f2c7c58e924f0b761f2292cc9b9021a26da911c347244539863378e60a3ff45ac90cc0ab0152358a92bce9f1efd408e6bc8f20a09732dc6b3523f843e48fa929c6db1f0642c27a0d187217641ea908d1e320f2484287cc7c30e0e1b447ad50218f861b1c8e08d5309c1430e6d9808f218645e280ac94301962502927cb1f0b822c72919caf103ca2bba79ecf3d0f7949269249233091a12143d6828d0f861e8c92787af202a03fc810834d06920d2c7af87bb244243e43e28f410dde494c3d4808f1e6a36b48ee8cef1d063aaa7a0c7c50f5a0a347198f410f62412c8118fcaa0971ec464d91fd0ada3eec7cf87b31fda393c82550f98f5a0a347da8fe122ee313c0b35021a466493c80a80ff24921ebc3e187a3091a12143d6828d1c6640840ae808f01261ea425484bb21f21f147928f410f623e6c3d981650ada456c7fd91bd0e16484287cc7c31f6a488487c9256a02b49243d7924f0f861e8c919848d090a1eb414686d7095e12c425084b30f5240540478f351b5a016c3de92190f66487471d91ff0f7649641a690db1eda10d46a984dea4b3408490f52579d7e1ef292ac4af09661ea4047815e99e333c467791bca4a712a425d8f24a4a333c467691b89cc7337c731524f8f5e123424287ad051a492c3de907b1b5a086481f524b9f923c3a926ccf523853fbe3879044a49349243e15021a0421eb291fc223043249143de524986e64922659cfdd0e2e4112924c48524921eb41468e83196648fc7f7879921b548763d784ed23b93fbe242848d24923fbc36d87baa47f123424287ad051a48cc10c87bd0f5e3f241118fef0f7648fc07f8e830f3205748ee808f19de41443d49241248932ce924848d246612143d6828d057a0b046e58ec119360e043e2878f196604d46ef921d1f761ecc7f68c7521a93fbe3d6828d2442326c7f75249890a1eb41468e83247e49243dd83b90db64934111821922c21ef42ce87a9011e492c3cc90daa49b123424287ad051a3a0c92487bb0db60ee426f923f1c660b046e58c9b0f5e41643d4808f24960d341a590db23223fb46fe85851aa61ecc8e984ed1c75492e84387aea49348fc2469233090a1eb4146921f00f645dc62787af0966059a923c59d23f149163dd83af0b3a458291fc4850f5a48fc3d4828d011e3cd46d6907aa4873d6c8e086ff0e2e3592920c6c5248148d609e81669fdf488410f82bd1d823fbc91a52418d9e35a291dd017067d487e910821f19360af46e5921ea3f336cc047900899673a0c760833d196647e4663901705de43a46b387c521b637443d8813d02c948fe24287ad051a48fc10f87bb04321ef491d8f351b5a3b2291fc48d090a1eb4146903f1b5a41ea7f7c2f11fde0cf43d98135243948f667d8d68a47716741d78db3011e)) (q (ReplayFast.packedGroup 6 0x37e69968df89c0f4a5470350f1a65a43c26cfcd9f1c1937a69968de8a22f4f2c88b5103a796440a87ecbd721f937ce94a8df2a2332f5c88c506997ae41a2707d3cb1c1d41b69e5906c9df34cb494a8ef8a8174a544d75409a52a26c26d2cda51395501e72f918ca80b00f426e5159a57a396c8ac87b0a8070a44146875ca80312d486353ff99be34b66968d64a7fb456c09d8fbb0f624fee38793f99fba41129fbc7030f854fd625e81030f514fce7c987c50aea15b43d88e4f0f65412e663904aa7e33a143d953ef9ce600cc26f53ed8b0215b48cb53eb8f5a42448e453e989d613943e453e780b60a6479a53679b5a0f349b38f34a7cb3dac3878e2ea7c70d7c1bf53e18f8a1c3c8e64cbb999632ea9efc405096a14929edc7ab07ee4f6a9eec7b323a621148ea53db875a45e29ecc3d10f5d4f5e95487a8a7ab16848cd53d39fba359438b8ee4a7a30d746b353cf86923ea61768fa89c571eac1d68e2aa79b16648a04dfba23a386477ad3311de936ae3288da98e861d828adc14722b61eca702cda51c0a273c6d489b7100a26e26cfd32d1b3e25744ad8dab1bf54cc6599933116694f2e5bd91f516f936966d29295934a4c644d3532d911e4cb43dd83bf11194cb6447932d0f56011c446532d911e0eec4464da9939236a26fdcde91bf549fe93f932d0f754ace95987b2a64f4af43e18717264e4a5298acdad2629408e8118ffaa7930eb49e253c79cfe1cd29e2c4af09b94f0e06684511ac635f474e53c18ada165a9dfc70f21c94e7e09f939ea77b18b431b9382a7774e0c3dd53b98086097405e53b7921a486448753a3842e4e8a694ccc91a514e8e9d187bca76b03e40b44fc7895e3f1c84353b395ba073c56f53b1839a4ebe0828ed4a75b03e469453ab8f760eec1d6925d038a1ea29d3c4e109be4a1498c93a6a75343743d953a78f52016c9c753a58a72495c6ed53a380b63cf261ccf35187245da9d0d3191ea2059a9cfc0991ea54e7609587b2a737159c2cb53999b5a3cd479e92cea72f3cbc8bd8c85272b312c6b14fd59faa1f129c9d06b225d418e047815ca71f0ee43dd83ad271d37e66fc8d9d20c54e466238f52a71f1ea4047938aa71b32348e7538b87760eb49c4c7a9270f07148b35385a306336c8045383842a0a2c15e538187721eea9bfd1f522654df61468e7ea2670a2c899537b843e0cf29bcc341102a0d0a917d22f0f894dde8e98ce723794dd66bc8ed2a6e7456c2838166a6e31ecc74291bca6df3c24797536d9eda212c747523581ea48d265bd0e9196e376a9b5c1410a3e058a9b4c4af0f514d9e14c87bca6cb085c85852bd9f264af29b1ce5b0a2646e29b0c1c70f754d7e140829722854d7607c935b827a05829acc7c326af1c548e053558f5e478c8ee84b31b5a459a9a9c3c9097241ea9a8c143269f03e40b3531da63a13829a6d18719b246229a5c6fd1b6237029a4c6d12691456689f819922b136ee5aa822316a539e673c917ea047408c6dd52fd85064bf299bc663266e1ef29a4c70f0dfa1cd29a3caf110222bba9a2cadd03aa2b7a9a1c7ab00f2059c6259198a68342448da52778f5639cc1d992771e5d4cfe0cf918ca67b06648c6533b928611344a05283a24627c49419128a67326e492b89b6a5074a0c5275337842a4cd28acd0b922b23cb46a98d68a66b4bec32d82bca6672434052890ea6632c7c40b8b1c99f73e1467d91dea65f03ec0ae52a98f7a0f34954532d95ba169c56f532b8b4a466a759d1cf101e3aca6f2c7bd0f5216b46f24d4b9f96352c7435329937237244db5327833e1ec2992caf103c62bba991cdad25f64c52990c5230eb94c7e8a587baa63b20e4271531b9f4e4c3a985c7af25b641ec78e8f6726163f2298cc4b30f5d4c5e96d907b262b11bc79a53139c5a43aa988cf351002038a987cf670fd645da986d0991e694c2e64b902aa61305140b1530784fe0a546b153058e821cdc9485303a27e068494d50b9a2b242e2980c4b7094635a2943c041250d434e739803521a6137296ccb1f04022c72960d2c123194bfe96e87aea117243420d890ea53f1eb494f8f38a5e3113c97852c18f864b0484592ff0dfe1bf438187ab0f6a066c3d9819f0f623e4c97d87af25ba1d843a087431cb64b6438a87171d0a35a46b28513235a33848dd52ffa5f61d7297ec2771ac54aa63de85e325514bee33386650f5a422614587bca1171ed43e2908b25821f0c3d590890cce4bec37e909d0ec21ea46d880871b814bee333875ca5f304fc7d650898f861f143da908b0f561eb404090890dfa37046d882910ec136c639d87371b2e1eca72bce570f6142263d587c521161f0c148827b0ece44fc39c87370f621c3c7478f6d1e121b4436391991cb642246d891c2a5ef1c3c7b652579b92361492b52f58f563c2431191991aca35fc8a152f38f6a04d48c952f19d8a111c6be8d64a5df360c87452ed81fe03ec967907aa1c3360487052eb8d824ba638a8f6c9e270bc478952e78b464502972c7ab00863ac47974d6f843a00fc6b752e380a601643e352e18e761d9296fc7ab1d62402a96ec4af24ee421a661ccc322dd4b6e6d6907aa5a738ec2705237a27e1d92960d2c1231944ee3d68db3010e461c967c3c90f514b063d587b50f864b0437f86fd0f5e4b3c89d87b1246e3e4c0cd87b325a61d0c3a092d90e2a) (ReplayFast.packedGroup 6 0x500c80887bd0e061c0403d94c102b952ce242848d295e1eeca5887ad29663da46d6907b27ea368c9104f69890a1234a578f690f753f8e74291d323ce1d042898d689ed3204c81f54b3890a1234a5786370f76204c12894b30f32351c7ad86d11d0a3da46d691dc9ed3204c81f4da9a88a40fa823ce1d22322d648bad06f1c364cc459154b38f5a1e643d994b32973500c80887030e0201eca5c54b38f661eec8278fe6a963204c31b87ad0f3252c4a0187651a8e3d6c3688fe72966413c3d954b38e823a1471d91e2a963094440986370f5a1c0c37e870129621ecca59901122ea12bc82387a8a2eb1e64a61504780f6041c0ae54b390260944381870129621ecc37e86ff0f5a1e64a5988130c6e3f9c82387a91aee1eb4a618107094245d46d6805b23ba1ef42768e851b5239446b28713238145d68ba8c4d1ed207a46ee54c3a0424842823d3c9095e1b1c90854b39fc24882a58c7ad1fda40447f34fed8f5a01ec7f654af8f76123424287ad295e1ef4a5894b327ee1bf4380821f057e3f84823815c9b473f8476b53f98f6236a42aa93f89bcb32ac1868de51b460c3a823c48d090a1eb43cc931923c6530498c821f057a415c7bb8287057e0a7c14d9047215a10d4a618e8521d63f8aa61d4c126324082a60c0fb01fe48c43d44fed9fda1eb2a5fc13f02c152f607d810709c13fb60a280c31ece36b47f654bb9fc23ed4a5cc14502c5411e6af904720ae0af2a5bcced19e6478a6d4c64d1b5152d62118429230952ce3d687992806087c15e4f479f924772a2fc12b28bd52c63dd821f2962123415f54b1a95e1ef424294b11e8d31f663e8d62a78f1c3430f8e8e9e8f1e643d694030f8a3f247a3808f0f5212bc83d4f478f5a1e643ae8f470f321d9439b94031c761b1c38593c69fdb495483d54b18f8a12143d6879927ee1c04a5893f30b0e15b47dd92551fda415c7e4907a9fdb12147bb8f490f321eb438093f71b82435406a8feca9631eb43e286ff29621ce439d87b327fa37047e5808f079a1ea27e5c70127ee37040b2808f0f5212f483d54b18f321eb43e287010dfa1bfc9fb90570ec23f2432694b11f96352c85254b18f5a483ca54809322ee058c8ad93fd1d9e11443d954af8f76123424293830f5952b6a548e86a95710ac8e154a9854252a27f7cfef0f6152a614e920f294f35dc6b14d2da3a64ddc69654a588564112a51c7391ac93f6e7ed87ac9fdb1eb46ef8ea727e615b47dd8fed0f6552863d480fb00b600e40e2808f22cd3fb69588fed1f4e326c7a452b199164ac2a4fcd690e6e1d92a4ec7a30b15526e7dd85750ada1ec43d98f9f206e06b47655261a4c21eeaa4cc7ad090a499aa26d305289939de3de859d1ced525e6238d62a92b087c12e82bca9274304a2a54918cb61d82917c7c50f1648ba957d2af0f161f12881c7ad0912440aa47c7ab22863ac48bf4e319c6218b43d5548d8f124b82a45cdad00b641ec25d87a8a9131eb479a8f67052e3e9aa43cd851acd3d1e3d6932320f533d6a2784e319ea3942842c09f0146026404e87bd260e421402d8f47228552167488c9b1fa9520e32d87aca207196c8c34c3b98762cac88f8b5b164e41bc5ac9103164644745ab910521fa38b65d68edf20d93b164a1894126763b143d9545fa4be517c7165393a2464484544912528f24e4a834cba920d22f82a40c7a91bda0054877540b921a026c4874e0b9c16502aa3fce731e5d5106a2087aca75f074c9d7547da1361eaaa3dc1d50f5151e64f484ef13cd44665ad91031c1e446265bccb715e151de3d6848724cd51d61fd8d64a8e705140b35471a11a3b22a37d469285e3aa4a21546d9aa638eaa35ce791e5d32de2d78aee9977185c3118d64999703d407e8ccb197632daa32c7b106225192a34c27705360b02a17cd631d520a0c15e513d8f7a44f4a17546781f6418aa32ced31f3e04f46ed527fa53a05829a0c7ad256a4d029a2d34524fe1ea2a31c07d1ac544665d59118a19f00cc86754618e2a1cd266bd17919ae3e42979c19f25e5517e4f489e728bb13bc09687b2a8b71ecc38b871521223a149ee5459998e40b2a19c5e32865515e1c18340a41701ec049920aa8ab1eac7c8883d2051514e7a8944e9f33130c2628f991cb551465f28edd1b25340668091caa89f04d426e544d826a0702a25c28720ae3ed47bb8e4aa893103c81b544783320702a22cdad20f5510e14f82bea8830a2c81f543f9f6a0afaa1ec13f1f6a3a42a1dce451f9150e68758fe2a86f1f0c380942ca86b0a2c79a543386161ef2a18cdb3263214840ae5037883240dc90c542f84ee0b02a16c7c30db618c47ad542b9b660fe40b15429a65e1ea2a13c3d10f5d5096290816698af1ec409e816718ae376aa11c33f067a0c247695421a30e4ffc7be541f8b2e4af40e0541d9d124622a0dc5372381317662e8cbaa8333bcc3d692b5252619548c351538616454aa0bc6db24ea3ca2a0ac7ab04ba00d48be5413806a450c05e5411a02e3d6a7bcc7ab006a3de2a07cf93033e4792a06c5ef0bda0af2706ce730f5530de3e2870d0cee362e39d8e86a65b1e5479286fd25c137c614d82c2a7972f5c9e58df0a20b4f2c8825295a52a4cb46c54ee1a52a4cb47705065a52a4cb48324e059c0a30da6b5d32d1ad537be9968dee9fff4cb47ff505da65a41726d0d32d1b41)))) (q (q (q (ReplayFast.packedGroup 6 0x3d6c3b486d1257a19f474e90b30f664ddc74287ae99db1f0c76a82b323ea3ccc8c692bd0e063e947478d471eb63ddc89f93050f624efc38b87c52342066c3d98743259a35046b48ced24e2194c3ae90dd9af20d2476952cda31a1f0c76a8703227e1ec49df87c503361ecc8fa87c30e06351c7ad87af0da24842799c7c30e063ccc12e942d0f753cce15987c30e0647d47478fa50b2e52dc9f982b91e661ec4725853306e245ac7c887631b6620ac32d86571e6a1ea496687ac9e671f0c63a87031f4a165c9f98f331d1e52dc29a813b1ea632143b2876906e2196ca2587ad0ada4372a5bcf770eda512a799c7c30e061ecc2b68e2906e23ddc3b24ed58f6a123471254bb891a45e2a25c7c51f2638a2954c7bd0cae4aa29dfd3bf0f853a363de82931d1952e674e875ca1db04d47124fb1946a456c51b531ba6361eb2698cf2f190a45ea7c2c64d0eb952be7b58e8ea96352c43e294af091a12147c28d311f613c361e691df1e1a3a1427392410e2647029fcc59d2709365e381870102c940de3d98f5b23821c5c38a86ff0dfa3a146b490371ac947de65182ef28453b061888ec09aa303f407a8ed320aa3b061828ec09f633eac3d687991bbe04d474a8fb103361ecc6a887bd051647da6a8c7b10f5a3544a608d971dae1d743b291e30cba3a1438a93f89b2f023c6cb4f47960e4d1c8804dbb965238748ba8dbaa06f1d049bb53198f8a0a940d78e289a631214a5787ad0f3250b43818fc69b470a8c3e34f85891a52c43e28485295e3e146d18d310dfa3e4c3cc87ad263208643de90371e8e3f2487691dc9e8f415c1568f46a1db08643de821f0c6233bc82892411ad20ee487650378c621e647b586db238133de3d88fdd236d3d1e7bb8e28a6331e643e28f930c621eb436d91c11ed64c641608e291eee415a98cc7c50f5a3f846d18d310e061c0498c815c9a631e646988764a723313c9c84d318f321eb4a018d311e8e1ea441991dc9e8f38e47a387bca8c312a425d924128c235a2698c7990c6233bc6af92411eb5368e6d187010e0634c43d68163011e1ea41d7924719ee1ef2698c7c51f26456c69887b3028a04ec0a18da3206e33dc3de50378f621bfc7ee87010e061eb46a88fab0f8a18c43cc94c1206e4bec1459057050e52e4a258f7729763a8c8db91a7057e3b4c11183230652470476a86c50b3e3ccca5b8d68a06f3f2483d4da38f5a1e64a0191f70f7a3f2483d51f7a93647da6a8c6cf0dfa466c2cd85a50f7a38e43d44d318f3234c437e87650a9e478a698c5670f6204fc7d587c51f261eb43cc8d310f7a53046a887c520ae500c8088f771b460d5c7144d518c6235426cbc7a9075e491a6a8c799242241ec8f186c50a9e47043b08d510b92172c8ce821f1fcd34c63d6828b2936086481f4f85a96252bc242848d0f323e1469894b50f5a1ef414587c51d7e1eb47f087bd0516526c79a4d319f561e643d68d2b1a621d74381870119ee365ca3387a899ef1eb43e2828b29363cd47f08ebea93736b483d4d978f7a0f348094f85a95e18c424287ad0f323e146cb949b1a561d0c39f87b30eba04ec38187b119ee1ea40839062a9371e64a5a87bd1c7212bc3d44e41830a38ba7c2c7991f0a1e643b28e410e0649527c2cd2b0eba1c0c38092549b2f1c043cc87650e021e64695875c9b53396c26f4dbba8a236ec5ac911899ef1bf425492411ad21c548e04e398f5a0a2c7ed52038a664702a58c4850f5a52c43d992030e061bfc37e87011c7233dc6d48d971f7649526cbcd9724a936a63d687990e6e415c3b0864d0f7a3f6c25787a899ef12143d693fd24a938e6a5887b3090a1eb490187010dfe1c0ca578631091a1e647d58e391b0a1cdc3b08cf727fa058c6d980810126023c3d483af20523f743d88da91f363e1407e90e923be3384a4d8f9f1ab640dc7918355200533de3cc84850f5a1cdc82b907b090a1eb432687bd091a36b467b8fde9c731e6471c87391f961ef4a5ac64d0ec13f2ea5794b10f661214901848d1f961eb41458dad1fbe1eb414594b499ef0a2ca5ac2191b953f2e24287ad05163f6c31887991f963eec8ad813b1fde1ec4a5a870f1f6633dc9208dd09f9712147e587ac9c7352c43d984850f5a480c37f848d27fa3f2c6d4c7010f5a1c0c37f93fd02c6023c3d48dad1b51491e04787a9079a491a6d4c7ad079a1ef41458219207d49363d8870f249a3fba901c7990eca1cdc24684850f5a500ca5887b3295e480c3de8da91c7249046778f469b531e6424287ad28063f2483d5203a4061eb43cc9403043236a2901c7990eca1cdc3d694030c62480c7ed87a89c731cdc31887990e6a1c2c387876d1c721ec46ef8135288d480e25484bb2406527aa58c7990e7652c43b25203a482480aa58d4af090a52c266cccd921413da66a691629a5b352c7438e850e1a34b2a58c7990f5a1bf438186311f8e478c90b8e84a95f123424287bb295e18dc409825104ae52c43e28f69230235149fa51818f5a1ecc7d387030dfe1c047f690111ac646046bf8dad27fa495483d53f58f5a1e64a46873b0dfa415c9fa87bd1fb61ea42578da8a7eb3a147a34d458f8a1e6438591c11a8a3caa6d3c0c51b4d3da63cc87651d1e52347bb870f0f621eb43d98fa71c9e04ec7a454b38eda3a3aa58c7bb091a52bc12884850f5a1e64a5894b30516) (ReplayFast.packedGroup 6 0x165a61ec5971c4a4af42ba87c506e2159c0a98f49187a1ecca938c630f86056c1a68c8918a6439472582af2431314e3d5928f04ba314c7978319250d32261a5815b19121eac947825d292e39b2644c7c519124884a74937699130d2c14f8fb51f4e033c3d683f923924bec90c55279c4a0dc43e181530696056c1a68597257a15d42b395271e921f143d993e51c5e469c7478c89292e3ed48fa8fa7251e033c3d683f91e4e47243de92fb2a35549e3e192bd0aea159c7a493e5234e4394a4b928ea6ef4bec1469376a92f32746459496aa4b3db429884e0aa471f0c78486d71eb550063d58f2f2296010c73994010f51546e10a82bca4331f0c73f8f511bc14e2e7478f6b23fd53ae14f82c2a9b3450ca6c94eaaa43450c3d54e6b8f861c3c3c78e8ea52f06b47c987b10b061f128ffc7b11ea6450c8ff4de182a60d241a68e8f1ed6165c6f085750ace428c3d9902d1faa04ac8f14de1a1f20d34747834902a6165c6f087c31eb61b5c7128f6b28221ec46ed87af252e138c09a81091f3e39ac8fe902d0ada3f5294bc34d1eb6054c7478f6b0f860d2c0ad86db0f76504494b9521075a1ea40a98f530f6205641a5815b271648648b583f927ce53c43de538b9d9236b49c5951aaa433d4c3d880af22864eac764951b8f7a0f447e482810f594a5e36d87bb0f5639cc3d5825d1e5d37869d285310f613c363d58f0d006a1ea49b390429e1b1eac12e8f2ea8c312b495f5173a5f60a343ae548b9b5a522c74291dca6eb405c728937506893bf636d8efd0f7537c6a6584ad02cd413e36d87bb274241ec77ece432119432e0d993f31bbd402e30d86210c3e402c3dd54bb8f5618b4a5d55198f861e64a8c87ad21963bf476187aa9dfb0c1c18487bd2a321eb477e8ca901fa1ef40ae80872a2e1ea2a8cd0cb0f321ebc183951929623892a8cc799060e03f43d580812a323b5c3ae5443995640441299442aa331eac04080fd1dae5462655c2c1057a09647da5519a5f60c243de86570f5652543dd864d0cc6197404095190f8a1e646558307195203f46c087651eee413c3d987411be247d49664df18f5652543dd87af1c7e0b0c6f8919922e61ea48a18fb50f6235dc6b28e7528c23c32827c081209e05a48bb8185019237847549296a1971e6418487bd060e32a407e90cb0f56546c0408e491dae1d749919042aa371eac3cc87ad0cc61d74a8d8ed6aa3f15648ee50cb8f5e0c1ca5881350f32165c95e81c0aa331e643d783090f7a0c1c65480fd2a3204d486587ab2962070495e8596a19704d486587ad1dfa546c0ae50cb9c9207047c690caaa331e64a8c8fbb1bbd54663d783090f7a0c1c65480fd2a324bec33187ad2a3e1eac0408168aa3f1e64a5891e51b2e1d943b68e7f1d1d54767849198aa331e643ae87611b7e1ce43d995190f563b5ca8dc08701021ea484e87acaa331bfc9fe8d96aa2f1ebc2579230a7af00cc02193d6aa2b0f448c353d7a7ae1eeaa89c4850b2d54467698fd51912469aa87c13b20b6543686a9096aa17508c769881b068554263d58fdd22d5541e20984111e3d54163cf8e24aa07199ca80ce45051a461aa7fd02d194247b2a7ecb09268e2c1a8bfd17f0f6553ee32487390ec153e63d98d390e824dc27efc7ad1fbe4c1c14a807b263553de2c38c73a57a4632853c7b30e86429a8bfc73b0ada3b3aa6acc970f5653548bf8c731e5d53d68088fdea06301e403d9030a9e7024c0469030a8c70254a3154f18f5e50ec83d517f8f565354a6b4e5d8e2a3972a76d4ed0f6153be3d594ef011a01e48a18ea922fd47ee1af836723f553be3d58f2f22f6026475454ed88424112818d0310f59355e6ab8e86a9d7358c8a180a71fdd53a672287aea9cf1c6c8db54e584b602341499268a9c71ecc742909123ce211c8ea536787924d9aa70c135231d4fd66af93f52009537e87593f4a9bb3a148ee54dba7161eeaa6cc09b1fdd535e8bd8d31292d4afe01a92bf29a93e3e7c78eb0a9ab00cca69ce7309b953463d6866727d5533e3d5861f082a45aa9e8d1e9234e0d549e84d2d9a5a1eca98bd2fb262d36966d289e0a81336944ef4d9f9b3e5022a66c66d0ce21f22a65c4bd020e1ea297ac61725e9492e92587aea74b3dac9d24c4186ca31029e1c0c527854d9e9b387aca4df15d49375211a4221eba9bbd3770f59505e80b94169e2f3c5c3da53c7a78e1f0aa4ed49d0f694dae9fb936aa7cf4f9c3d653ab87724eaa9e7c307279d35be09b8d6ea4ef0ee493b513b810244ea869c04321a54d4e9a987aea9930f243d75255895a4952916d22d0f5d48c691887ae9a474af469154118e065042979d2f30f694c3e98787aca98f40d481654c58b52466a9fac7b303360d8481650098f520f2c8044cbd997a359a6a2cded002243ba8c0c73b1d9d3d1e5868b0f1e8e2c22850d1f51d013f2e2f28e76a007469c40591a0a4e32bec57b8b11161a2cb46dd504da68a41343de5377890a0fe48c34efd8f323bf2993d3f706e23ddc3b24ced8f5a121c8c350dd8f6a12343da856723c93cce79987970f853cce8fa87c30e063ccc3d5825d0f764b363e186db1eb552de7b594b69e671f0c76a870323ea0acc7ad8d471f4a3ccc246868d231a1da47bb913f260a1ec49df87c523421d749668d4121ba35a2799c7c30e0647d47478f33231a3b5467693271a8e)) (q (ReplayFast.packedGroup 6 0x2bdc8378b13164d50063d6807f1e693c1e2b68596a67b4cf43da50c9a1923c1a772c79f0eb93bf64a18941019a535a867d0cf0f554a0e3d98a8728f24a0aa91c6cf0f754f4e0cf93d30f6139763d88d391cb9409e3d98e85204e4dc29f9c7b50f8642d48c987b103364fcc3e24f09842e3cf2a6fc7af2422537c8f153f1a7e2054c0ad87af1be21eb414692db1e694fc60ad93f11e12548aa64c1c722e13c263e187bd22be1eac7848f2f0f5e518484e87a8a2bf18b48fa86310f760a24a8d55238f5e4fc43de952302a605641a5815b069a37c48af852529923bf43e2515f8f6a1f0c1fc84050f561ea495f8d3122f63bfc6248d631afe3b348af87c5267e46343d8871708423b928afc7c31d021c3436d8e8f0f761e348af4efd9d021f0c77e907aa9931ed478b933f1e21366e6cd9388a7e71e349df50bd8332066c85e87b0aa4318b47ad4f0d87a21eba9f8cf510f5e0f4483d536f886a1eac739936ea94b1c84a524e0d9d124f32849d2490f553b2e3d88ecb10163c8a90ad2150f85378612994ea987b30f48cc4f95988e3d229bbd3770f55548e3e187992a454dde12e914aa38b197c8485427a84e1ef26eecddd0fb2471277ece451df9548e3e1815302b2056c1a4834d2a461ec49bb8f5b1d1e3dac96686d10f763e543d78df11c86494c8658ddb274a37847648119090a424c70684e29f2b0d343e193771eb61b446a395230f62054c0ad87af1f2a393c9f88f0c9f2b056c0a987af1be21eb41a693771d1e3daca9187b106963d4c6f08ec91b5a3cd47ca82812a41424e6d6936707a21ea48499166a6ef4ddc3e193f302b6532431594010f7553269bb87c329923c249f995230f62054c1a5815b06920d347ba86d71eda46647978e7322aa1b5c3d88ddb0236431c26f84b7274953263d593778f864fcc1a68f5f0f7618b410f91f526ed4fce3e193f30f5618c48fa862d29921eea9bbc2bd226a4df49bb87bd27b21eb2a64c21f057a4ddc72387aea7e74fcc3e1815b1e12466405e86310c5a1eec01a8c631d061ea43d694c926ed4fce9f987c52a461ec43e181530696056c1a6940f02e605d49378c890f56450c97a91558f56450c6bf87c31e1230f48af87bb0c3639d476691550a1e3dbc29251559c9e1eca97ac7ab1e121ec497a87b31bb2455486c4c898f860d2c0ad863123ea18b43dd8c891d0644d49bb93d90f79503ea9183710f86054c1a5815b069a503c7b5936d0f7637f4a8e87aa9bfb1ec43e191431bfa18b48af4dfd8f621f0c8a18f0922be4bd46fe515f84f252526fecd7f0f663d24a4b80d1019237f43d6861722bd503e0a995231bb61ec41b887c30696056c1a6940f0f663d24a4b91f10f563c248a190df1afe034464b87ad0586185c8afcecd22bd47c61b887c302a60d2c0ad951ca81f1f0ca07951d0f55503e3d887c32a3a450c6bf80990f863c2497a8c3d1ce2087c3dd861b1cea3b3428785251edf12b43d753f3aa461ec41b887c302a60d2c0ad8349069a4fcc7b7940f02e647c462987ab1e12450c77392f58c564bd43dd850f22961ea425a83f50a49314e0b9951ca3e340b47a48c5d292e0e6aa8ec6310f7618b410f862923ea187c9be8e7f187a39c497d848507f2311c9f58f48a81f1ec47a9940f2a3a1eac9be8fc0aa3b10dca8e4f6fa7e6548c3d887c302b60d347b581771ede4db480b87bb23e24a3a9f9d5230f621f0c0a9834b02b60d349f987bb18a6202c7b78ecb202e47c43d58f0922863b9c8a58f2f25ea1ea473984b507ea1494674918526ce1eba6fec21f04f20b128f8c21f0c5a47d473f82bf06ee0e1c1a24c538f62376c7c9819f1bbd4fce3d887c326da18c4864862b1ed61eac7918ee72285548e1b887c302a60d2c0ad834d2a461eec9b68f6b0e1e4fcc62992cd0c6243248cc53f3869a548c3dd93f321924b329f9c34d2a461eec9b6942d27e54db69b687c2a7e71f0c3878f6b02b646641b8815306964fcc8f88dfd1c5147c63e193f30f661c3c3e2819b23e14fce28387c302b6466479787ab2a461eec1a5834d0db63d6c3158c3d27e61ea4a3087aea7e7101429284b90f5d409e69991e698a71f142b38f93289637f6a4b8f48987b1eb41469177292e0b0aa00c7ab1e125002a91d523187a054c0ad834d1bfa1eb424287ab04ba3cbc9748c53204d37f6a91837102a60d2c0ad83491bfa15d42b393f30f8a1ecc7a48fa72a2204ac3d78df123c537f61a692e9187a37f4242848918c61eaa974c7c30d8e4ba26fecc3d069a056c1a595231bfa1eac63181531fe643ec7978f0d18a71f0c3d790eb0da2434a7f9c15b2a46054c87c87af21d63c363d78df123c5409e3d78df123c537f63e1848d043e0a349be91771fca372c6fe8d4721f21ecc283926b23cd548e61e83710f86054c1a5815b06920d34a9190270f5a3c342468f951b5a087c146937d22ee3f946e58ff31bfa3d6c73585070ace479c76787c51abe43e472893751af2128c7744f0d9e1a1eba644c7ad043e0a34163949722ed318e10f825d051a0af2813c48509121eac947821f04ba0afc8a594970f52469428393deaa4730f43e1815b2a4612143d5825d2801548e3d68c3d069a548c813848d051a39f2a93ce850f5d409e1a687c30dae409aa91c7c302b6548c3d54c3d86e2054c7128c3d2a4e4af42cb5523aa465002a93d02d0ace) (ReplayFast.packedGroup 6 0x40447f34fe9853e3fa27efcdad079a3f7c3de53b7a03a4edc3d84c8999121eba9a2c79b292136be6d787b09d673acc3dd4e059b4a27fc7024da59b3e36944e293450f62502492c89cea68b367c6d290191389413682687bb268a3fe43de53b39f6a48828a7c7c30f2a1bf48a74d9f930a367a7fccff927661ea2a8ed169189a358a813cd7d212146ae296916aa99b53348d54f57851a038aa28d4511b694b2633192c9266946063d9857d230141a63a087609ab335746ac8ffaa3e7088c10c87bd07a23f3a7f9cff323e541b622987b2a68f2c0458a8b17160e4d1c57d4e0f9c1e41b45d590689fe7418460952918e861ce49484c979b66325a84bc093212d51ee2d3947aa9bf166c6b4545786060c1c6b355158f5a198ca8a4ca7a0f633bc8ee520996aa088c5a94f4f9e9e4822911cc491ce150ce95e913f1d0d4ee68c781c1257a165a86fc1c522dd50066d683d1079a3914a0087a8a5eb1a4434a86970d164bd486f87c327720aec159825d0f7650cc91187611eee329c19286db23823dac3b791a0994f1d8474987c30db64704a5b8596a4474bd486f93b9057609743dd85ed0d221a549118341067a405c3e1918f1db63d6c6538dc118b63b4a911d3b904ba1eec3d781350f861b6c97a90df057650cc79985e30572096415986910d2a421c7ad91c11f7e3eac26e8dc11dae3dac3d48e7318b604147de93971da6327c1cd81b3258150ce2f685e30f7a1f0c34886952866488c8ab83610f66515c09a86db0f5e3d6c84386fd2985515ea2b81c0a4471b6c86d53b98f5e1a5c34a93b924461ecca6f92bd1fe5537e34a87c327721a44a6f92230f66456c7ab90270d8e1b44a7c8e3b2a39409e3d987c31eb647049ac86fd0dfe1c5c81394f91d0a359481b8e5b1c76479c67291ac9eaf1a2c34b869525ea437c7ab822327721a446de94df22b64aa43e193d71e5e02f420b91bb09a63b5c7ad53d7826a1f0c021812727ae1eec8a994230db61d843ae8d7926b2513437e8d68a4474ee486f92f50d221a5434b819b1e2e07042cb81352446496e8e08edb0a62532c2705223a1be066c34a86971e2e165ca6f81450286456c345869125ea4ee46de87c30da21b6c3dd922327ee1c6c84391e324b61d846af8e511cb63a648db8f2f082e02f292dd0a329e237f2911c5751d1e1d743b48f6b214652dc7ea82af24463ed2a6fd3b90f86437c97a86910d2a1a5ca6f87b303363c5c6e081c10b2e3d6c74781352742405c29884e31ce63cbc9d587bd29e23a2aa6fc7af0d2a1a4497a90df1eae088ca6f94cb0f864aa4a618dc10da23d6a954c13501f6354407e80f50f523b4c954925b067d537e34586950d224bd486f87c31b82059c9d08d470eba43e4a6f4dbd833e36f490c8ff30f6548663e1933d0b2e370429a8e8e9b7b1ebc0cf915b027605c46de80bc9fe746342b385969b7b1ecc6de8ff3026a07026dec7b31a6e53e42b3918c9fe739cc3e18ff31eb6137c37e8e5a9fe71b443638ff2a773437c3d8819f231a4bd486f87b1033e1a4434a86970d164ee43dd8dbd03821f0c09a85970f5e486436893191d1e4fdc6e0908718a54c663d781390266067c7b587770e361da43ae8f77296e4c6471782af05461f1c1928c3906fe413c1a4813d1da548663d787c31eb63b6c37e8dc12996314e09d94c30f654ee63e192cd24ee1b6c9dc944f29963b5a9dcc7b1033e0702a36c4dd28da137a7abc7c30d161a5c34a869125ea437c2f68f570bce1ef49dc86d718a64d647ad92191e2e1ecc37e8ed72996484290cc6950f861b5c34891c10d2e165c29884e129963b6a629d0df0f62067c3e1868b0d2e1a5434892f50bda3d5c2f387bd0dae314c3dd91c11eb63dac9fb92190b2e4adc16394b705121d8295bc7b1055e0a7c95b92a0a433437c0cf918ca7731eec9dc87af24320a24a7282c71f6a525c625930f25da33a60b493f102cd48663d787bb0f861d748a393f72432528472492ed19d148669fb87bb201a499c7ba87a89fe738ec9084ce98f5e1eb41458e59210e41ea629c27705360b1a64bc3f902b947c607c8d66a643532c990815c9bfb455c3de52c58f66352c95192c4a1bf437c6fe87b10d2a1a2c8f8918d227e1d828f8d0df1bfa1ec43e286950d1647c43d9873b0ec147c63e192f50d221a5434b868b0276370474787670eda165a86fcdfd0f621f0c97a86910d2a437c09d91f10f761b6c96690db0e02058a8f8c7b102764e840cc91f10f7a1ebca1d8eb6a3e309743d787b102760a2418594e521ce4ac4939908d20f5437e3d990df231a4af48f88dfd0f621f0c3e292f50d221a548e08f5b0e164dac3aa87af0dfa4dc286fc7c50d2a1a5c2b68596a3e31f148f8856d0d2a1a5c2cb51f19bfa1ec43e186d1231a4bd4348869529c21ebc36d87bb04ba54746f884af02d61ea49a5c03501795476a6187ae9b17362c3e24dfd8f861f1438792f50d061a4434a8e8f1bfa1ecc6c5c57d1b1537f63e28dfd2a3a4d2a6fec7c50e1e42cc6fe8e86aa3b4af46fec57523193dbe37f93eaa5eb1a5c345913b0f5d330e6618f80a4d3096c14a92689913503c4199210a81f477483d8d431d09532ea6587aea38b1eb48c391c51e4d34568c38d15284150362f2940d05121ef29ecce73077a1eaa8aace7309b953961a594e49cb336b41e48e591e693dd6043932ea0df))) (q (q (ReplayFast.packedGroup 6 0x43dc6db9331165537563188dd4a5cb36b47c04c698f5631a4635808325c9314e6af8d68a117422c6b2890d0842243a662c7b1205a4ea46628c52aafb43ac816557b93e24f1aabcc099223144766c4904d16262ca45919175223a383ea72952d1c1d4e36a65924fa6ce41ea78dc7b5091a3c6a6b7c0591add3a9675287b4a2333e5c6b191fb27514aee3d791dd1066478a759c7ab01021ebc82c84af2a2e1eec8f1907b0f7a4c8c72c876104fe153c6af87b3215a3fb48dd8fdf1ce63ac43d88eb3202e4aeaa97c7ab0f5e3cbc96e8eb120f603246d68f66a63f1ebc36086cb27974f2c908519da33a1eea864c7ab219218ac98f4d8d99a23e428cad19502c64af4708d15b1fdd4e9609d93a4a62b4bec98a4e6da1ea36426c7c7370ec138066d290ff29d2295c7028e9b2222361c8368de91c02382c4e089dd13ea3bb4a948a531dc63bbc6c78e6d1602442c4eb89f11c2254c4527912922463634a978afd22322c5ca9e911b224a44bc8358df31bfe35ac486890f083a107c9274f479ad63d1a63ed3a30f5155666ff8d8d1be654bc8358afd2ab13ace759917ca4d349a498780c318f94c6e739803509c61ea425787ae98fb1eac3dd8eb1042e45f48e7925d191a31f2934c7bb0f56085c934931b04aa4e348be538989c24a1426f94cb0f5239cc02d9388992b55b43ae5387806a4e1aabbd5771c52328464a9176aaef324464e9176aaeb1a248ec539fa73e1ec2ab9c73b0ed1331e7008e0aa6af1f0c3629356a33b17b48a48d4d233a20bc8b1526fa4de331c7cf532b8d9e4caaab1d5630f8535ce07e90e91f3e0d546ed52ef825a4bba8d1c7c529961ebc3d5907b29363f7c6b78d311906044c08e802f234635cc15487c6aab35564a9e55718f661cec37e93709d673234759506fa0de37caab7d12313ae44a44f893c7149d5566aac911aa72b4e549d44f379e6e1f0aab6d2fb29363cd2ab5c7ab251e026497255698f8618ac36d8f5a9e4704ac6b34f059e0a2024791556787ea1ea2ab2ce311eb5558e387936caac33cd4939948b0f65557e32b8768988f4a3c62392e4aa6b3994a9a87bc9e8f37fc7a3555d993a40aaaadc13f1d95556689791249e8f446c6f98f472249555e7058e011c06257499d8d6aaa9355243d755519bfe37ca971c3ff0f524b8c3de805b07f236ccaa855558f7a016c1458f3eaaa712348c754c7a98e1ecaaa8c28b1e69413e82787b4aa9f12349e05391993a4e446b15545aa8a1ed29d1d3a30f79553624693c0aa8b123478d4ca5966a1ef465292d925325512a82d5050f69552e3da87891da1552674291e2a7831e4c9e04c61a3d631847a455479b1a54bc57e953ca9471ecc7d394a2aa8b44646c955439ac63ed412882c4aa830c1c3e2945706aa3f52a9fc11f01ee41526f6c7a921de37b400680110f8d54f66c48b13209a54ee596953a99671ec46598d64aa7736dc82354a3a75231848f552e3a5c60a34a515539a23a54b2a28d451206554de77791479b1e39b2935c9e924d6279aa82c48d2a094a0e3cb8e8a9b4f250c6d389409b470a946d153d38e9e153c6ef503d8f6a1e64a588e24aa6b195c77253c79c2254c261dceef2246363c6c68e6d187541be6b58dfea5c70fe420183ef1b664b8c3e1870120de4f1c3e29535207a4f4c72f92830f654f1e3e18785278d41be3e187011ea204d47d5931725b61eec837875d228e3d9c79a821f0f8a1e641438fe91f4e1ecc94193d3231954d63e187010f32500ca51506f8f861e147c2906ea5c71f0c38087b50f32500c1fc8db325c63cd2a2fc9e928be279aa99c90d0832243a6fbcd8d2a5d468640691a0a9470fe46d992e31e694f1e9e394a30ec930eea9791189a8b41b44ed952b21fe53a452b8e9b1bde380470589c113ae27dc776952914a63b8c8868d91250e27c47089531149e44a48878d8f1cda2c0458a8e052222361c6fa87a91ad637fc6f993931b1a54bc57e8b11165a36dc8238b0d15ee36247fb8d451df13c4689f819b1e21405680a89409e8f41ac8974ddd9bba1ea2941c7430c9a1d7a7a5cf4b0f5d3ec67d89282a09b41347a34e0b930a382a904d20918754e4e7d89392a52b3ec44c2904d25293b867d889851dc141964c29064a1e326148784dff930a37fa880d04d2201445e90491169b1341346c44ef99f62261477c4d87a09a361a897cfb1225d38167028fb11bed417e7d88e0520bd54c67d88a3eaa5f4134573552da4122d5a6d2cda513f1367e6cf89c6aa5736944fd55299f622902a74cfb1148539b68268ae8a50f413457554e5a4122d62950d20916b541b66cf89c49b7b2c4457b8b2d1b7940564a1901520d94ade0098ddc9ee31ea46268f70a09f52c4a4e52e39b5a410a7b9c1e1200141be9e38d6498b3316462d902ca47348e43da50af80f242ba9e5c4bb095235a288cd20916022bf458b8b2b223e36dc88c93cb16b253f48374ec184323b028b8d1711ee6084c9714c539f3e48aa98cc13b0102059a90cd2cd0c561f0aa86d50d02c551367cb91d6a37704ec6dc53d7a6661eaa915d22b1bb53cde3158f36a5532bdc6decb0d208f48248235465a8ca38ba8d6c4890f4e165a6fdd0671bf5497e92f87aea13f1ec43e28d8b0afa427c73050479652411a81bc7b3028a40da8f3c7af24221d0471d50378f66030c7a44ff98f5a0f448da54099fd2) (ReplayFast.packedGroup 6 0x4b4a62cc53709bd32c63d994b9258232c409d8c591e2e1f1262cc7c30f6a4efc6e68e1183364a5c7084cb18f861ed43d98dc102c6059c9df8fa519621f140cd87671eee31647ea53598f861b1c9ac5539aa723bd470c51c38f861b4437e8f5aa55b1ec43d587c303364a5c3e292ad1b9e1c3c96b93490dfe394c92691c3216613447308cdd2551560e9fb81630276456c3da848709161204ac194f71e2e06148228fb31ece4c3c7298dad0f7a345c3848f99236138463e287b10e1e1bfc6e08e531c2152e63e194b921c937ee343862b0f7618bc316914b26de1ea425790ab1dc952e63d7862d0f56020431587bb0c5e3cbc8a58e730f5212bc84e90ab19294396a9690e50f5e52e43878dcf1cd637ec2ba86db0dfe1eac3dd8081251e53ec6e08e5722b653b46b254b98f5e4394a9687b30f8a52e49fb86ff0dfa3f4471290fd21fe165c0cd8133027215c42b98dc1210e496c8ad902123c655b483d8761202e1c6c36d8cd31abe42b48758cd51eee1eec72d91eb236e031c05f8ccf0f9235d43e391550f563f743348fd70d364eac2ef87bca2ab39cc21780a122f53f463d7848d0f5602047e8956d1c2e4da27e8c7b31fa212343d58081091252e437e93f70f5e43948aa871b0ec23acc2c38dc1210e456c8f18d5f1b5d3ace3d78ddf202e1eec3d580810dfa4fdc3d98fed1d661ea401a821f04ba505ca0a91cf039640428aacfd10f7612343d58081091252e49fb87af1fda421c8aa952e9fa312343d5808129724fdc3e287af2a5a1b6c7df935723821ea47b590531c2e3f440cd87611db63ddc0828fd49fa31ebc36d8fbf0f52377c70b84890ec23f4471c5423833607027e8c7af2a5a14c4a5b931d1c760abc7e88fc923b9385e97d86571c6a1ef287fc7c32a5a165c87e90ff0f761b6c92d50ffaa5a43f42cb87b329721f143e190ff0cae1ef410b8e172382405ca1181431b81385e38d853127124e9c3d550ff9c4a165c95e90fd0f86087c87f91c124a6385c66087611eee3b5c62c8cad2b3543fe87e85970f861c6c92d54b98f8a1f0ca96921925d23a2c7478f5b0f761ef47b58717202e1b44a5c90cb21fe122424687ab010255dc934931b099e4c5c3ae52698f56020493450ff8f5e3a2c3de90fd0eba370c98b92fb21fd52e674587bd042e405ca118d790eba1d94a5c8d6925f6357c8f191dd2576532c26a8dad0f52023c71a938719ad56768348d68a5eb4bd434d50fd8102430c3d554e9a02e1b6ca748344a02332348084e17a02e1b6c19f94e9843e1eeaacdced32b36359a872c7c32a5a43943d7939b29621eac04094e91c2d4396a9687b302761f0c87287ab0102370487e50e582761f0c246862d2186165c29a8dc121c9566e174833eaa5b54b46d98081011e1eac3d483ad29761f0a705d0590f7554a62a78760aa5b1ec4a9694e91c2d4e1e9c387a8a9d31f0c37e93f702ba532ca7287ab1912478ca618d39215a18bca3f54e58f8618b4a614e17a4323a2c3dd87bd1c2e1eac946928f01324c1c3d78e8b0f7a1d746e192a1a62e43fe7ed93689c2f1f0c3168f5b1a8e1d9436891e6aa5b1f0c3d887b30276370487ec7c30f5e04ec0b18df122723252ab2c7c30dae559288bd11721f9386670c952caa5754ac70b4da59b4a43fa6f9d52b21fd367e6cf89dc9c0f367c4ed506da0da276a6ffcdff1c0d43c68788df29c3b38749504e1b9c36539270bce1729d143fe87f94e89c2b3854a944eed9dda54a2701ce031c1534b669687c4a987530c3d75569908655a2ab6c65b2ad95636ac687aaa2e345c43de55998b2e4632808d0110f59412e2ba904aa74b06649d2553f820254fa9e8d3d10f894d5695d9354a9eb53d43d64e0f8f4e383aacbc7871c1d35ce6b987b09c1b3414706540fa81e1ebaa88d5110f893c1e3c88f06ab2356443da558fab1e1ed2a98d5310f5556563c98e0ea19318b48645435a86a1eb27efc3c91fbd50ce0cf94329cbb34d472e4f71a67e1ed2a7ccd3729f15386a7087b4a80b00e4a0253498f0a4d22954d2a90f553c1678287b09887310c7b85003a0061f12ac9d4e10f694f3e08293ceab23159c6ef4dbd8f762c249928dbca0234044939557b949e275cabd558f890a4792a98c62d22f14ede3d592a922f218947ee5063a0c64eda9a3cb15268e2c22709ce132a615636954852f09c54f866af8e5a9aaf1f143878d5727c1394e3e2840d1fba398472952d78e164b5a943d15b02bd447e88f92a09b233644943524d8e721cdc926558b95fa2bdc57f8b17162254ee586953aab133f6c3d452a9a05220fc7b24e0f891a56126fdd4b12b0945d68ba8dfb1c1d48ce1118f28994b10646b2524d9fba49346b4529996022c5487b92991b262bf46528b111ace2cb491992a89c7338e43de50639af654ce486890f2a66103c6b24c89a7ee322490887a92996418a693c7390ec2349c85951958f621bfc7ee870127ee37049fe9194ab0f33e467b55858aea165aac1c48d2319560636b8f42a5df478c3d9813b033249bc977902ca0bb023c07d8ff09b3b55448354fff9ffe367482e557f9fb61ef2937d2110f660664a47c13b2afb1ebc8f192112af939b67369286aad73a74ab94d9b8f52016c6cd4c6998d21eac021956b00ea523a825c0fd01ea3eec3d88f97199640b4825926ea66303d40a181669b6f12249469272a1ef)) (q (ReplayFast.packedGroup 6 0x4af409a81c0a7974f2c6e794670f523c0ca9680811c92532c941848d257641ec2cb93232a514a0e6e793cb1a5a392407e80f5299602043e18e310f5e519c3d48f0325064bb483d87bd026a3964991930f052a09fc6df94d7188e1f14090919d2a1534b66968ed50f5534b676a8f031a5a56443d84d2da79646ec7818dcf0f5e54b43e18d2d29821ef4040935b1a7e413407e811f0246542a69fcd3f23b134b69e58e48a09b4f2c3d78f030f8634fca9695910f6246ec82691d98f8a15b439d948d1b7e476437e8d2ca09b373c9e580811e0654b43e187af2b221ec49ad8e31209a532c07d80fd25da478c83d90790f5213b46d6931f233a31a4840908321c61bec76990030ada55d46df50e3a1c64cb4801519d8f5e478c276919d21c21bf4908504da7963922aadc7b10132556a6c4cd8920994d6e07a935aa7974f2c3d752e1891a4792696c67b1a594f2ea9693f71e063b949e592e11b9e1d9474587bd1bf652849e992ba9bf748643dd52e19e064b843e2952d1dca4bec6e18e8b0f7a3a540e08fdb0f623e5c3d48dfb27361eac3438e591eb6351c950d07b23ba350474253cba7963c0c3e193f72a5a3b543d58dcf25c2020477292fb264e3a2c71892a119461f143de93f71d1e351c8658f6b29163e7471752a19e061f0c9e58eaf1b9e54b476a87ab010238c49fb92e1264e1f1474790cb1ed651929e5c1351b9d426e84d87aaa1c31ebc3dd919d21c24f2a8cec7bb0d8646726fdc48d0b2d34fe32986ff0eb954b66e787b5026a463a6e7cdcf2a5a373c3d78d3f0f5602043e18f03273637ec9ac91c323ce32243b24d3f9b9e1234781939b2a59373e3da87c31e06373c97d865b0cae1ef47ed87a91a7e1ec46e687af246e12bc95086fd010253943d54d3f9a7e373e6e7949d0f61373e3e18f030f6a1d7437e8dcf010237346e08c89257a456c0b684c71ca9373e3e18f030eba1bf43d5862d26b23222a28d4510f8934fe97d865b0cae1ef47ed87a90c923c0c3d784af29364aec95084ed010234fc3d5549d8f6a1d8489f8dcca26f0eb41dc87a927461eea658cc71027e5432950d2fb25421eba69fd07b0f5e42741d693c909c6396c69f875d25f6194c7ee8f351cb236cc9544d979e4a1cdc7fd4f039e061ec43d98d970f564b0404091bb26324fdca65956d1dc9365e3d98d971e061ec4658913725de1f0c0408db3297641741d687a8a5df1f0c31687b30276416c7f88dc1299655149938f5b0d964bba6cbcf030f624cf43d94f038f6644dc78192c11962365c3e1949d0b2e4a5c09a81c09b2f1f0c3d991371e061eac04092c12662365c2448e311b9e3d6c8e08edb0f8a37047b594cb01fa1ebc941956d0f7a3b4c3b0930f1eee3902781cf030c5a1f0a781cf030f6644dc6588e0f2a8a1f1409a94229e07365c65887b31e063c5c3e24d9799621b5c3e15581830a4c3aa5cc6d70f8544de65887b3226e1ec409d94b9011e02043d487ab0f861b5cac095212996365aa5cc7b3226e1ec409d8cb102ce058ca6593f70f861b5ca9087ab218e3d6c73990fb1e5d5486a9087c2a89b0664a265137996244dc6d9808f01021ea43d583ad25521f0c36b862d28364a1289bccb10f8644dc96086d70f5e52e49fb86fd1dea1d8499084e127c2478a89bc7c319621b5c3168f5b23821ebc9fb908709c214c489b848d0b2d44de3e187b319621b5c3168f031e2e1f12a5cd4b91f0e44dc25792fb0cae55fc3d454b9a26e3252658ccb101021eaca5c95530f8618b486154b9996202043d594b9026a3a5a658d4b90f8638c4a5c87b319621ec482d93f71d161ef46ec87ab1ade3fc407e80f520ba04ec8d1901705e20bac08a91bf195e359c7b583051bb63c140d581a9013e028c04c930722e207e40ff9038a3471ecc65887b12346511ca5c905b27ee42d474587bd1fe203d407e950b2a6a1f148258dde9bb33b54a5c8cb10f621ecc8d190b520b64fdc7f880fd027606643e1862d28223e94a9a8dd918ba51647cf51a3a9721ecc65887b1023e3fc2a59d4b31bbd4fce40691a4996332c43e194b90f664fcc8d18e310cb6195c3de87c3261e032462387bb259a3b5ca65956ca3471ebc3e194b91c621ecc3e194b919624fcc96091a301fa0bbca8c8ed7067a3a2c10c87bca3471ecc65893f32582468c74887c50f6652e49988ed30f8632c49568e65202e048c76d52ada5061ef2748cea70f85468e3e193f3258207043b094231dca3e5c3e28dc10dfa36c29f9c7c30c5a4fcc8d186490ca61ebc74887c5207a066c0e04e918f8639ac9fe8dc0a3431f1476991a11d21468ea8287c327e60704a238e111dc94fce3e187b5216a464c70893f2996352e4876868d29721f0c09a87b50f5e3b543d98ebd25061ef498780c9188e1eec7188cb101fa1b6c76d4cb18f8604d43da87b3261e02fc06393311d4e1f148658ed319624fdc6e08ed7265e062c0c691a30f5132c63e18e8f0ece3ddc9f25283a9823b5c94154b98f6652e4658933d0f6132c665894b9255a563604087ab011e1ea41d68db325521f0c37f87b30f5e12bc9e4958d0e363c5c72952ada9721ecc65880810f561f0c316808f0f520eb46d995310f6a4aa420a840d1d3a3a3c9df87670a761f147bb92ad1fc2392a658ccb10f5e3bd632b87bd0cb64bec7ed93692ad932c6a5c87b319624cf43d852d39cb6) (ReplayFast.packedGroup 6 0x4d7c94690850f664cf43d8870f1d1e43ec864947d0f5239cc257936709c6478472d8d5f1ab6401a842c6db0f761b443639084a51b1b6c3dd87ab0da21b1c3e28f17210a1eca9afc28d2a594d8e3d893631ad1320e641948b0db61eec3d580812a5a1ebc1468fc7271a4b6c83d87a91e6a3f2472193a29907522c36d87bb0f560204a96834b19064d7c7dd856d0aea1ec49469579251d4d7e64187af2a5a0d2ca32948b0db61eec36886c70f5602046ef935f1c6a1ecc9148db70f6239ac87d90c928fa1ea473984af26ce138c8f08e5b1ab6357c8024db79b6e165a914c7ab01021ebc1a592290f6239ac86487a9095e55929afc7ab01024a3c3d7834b05024d7caca94d90f62456c7358df121f64324a3e87a91ce64d9c27191e11cb613c46ad93f499071ebca96834b29161b6c3dd86d10d8e1eac04087c519063e5c6dc928f272a42143d98361191e3e9c07191eb1b5a43ac8ee50858f5e554c95092111b5a3f24a6593c5a70e1ef26dccc831f2e1f143d7952d06960d24a4586db0f761b4436387ab01023af41bd8f351b5a36e43d9836124e60954647951122fa050c01a902d0f5243ac25791e09b733cd46d686c72541320e3e2952d0696522c36d87bb0da21b1c3d580811bbe4a3c9ca8e350f66066c1b08c8324e612242cb52298f661eac040928f251a067c8a1835f02764ea271ac7af2aa63a143d4859723ba38d49145395a51e1f14140836f2b2a1ecc0cd93951907320c6458e28ab2b1ebc3d58e8523c64aec6f887a9006a4e5a9afc7ab01024d7c947548b8f56522ca32952d2b2a37343d78db921f643249e2947c9b731ebc3d5808121b636e47e390d706161ef481d8eb6a1af058c8ad92bd06fe38cc0c38ecf25b64c42acac7ab28ca565487d90c928fa1ea473984dd095e1ebaacad5950f621eac04094652a5a436c86b94cb1b721ebc842830b0f7a40ec75b5085aa5a0dfc851907b0b2e36b42448f349b731eac0408281052e534aacac7ab28ca565487d90c928fa1ea473984dd095e1ebaacad5950f56522c04094652a5a436c86b8db929961374739947d22f605ac0e087af027204cc83d956525b63f243d48f351c860aec84255958f560204a32952d05020a5caca90fb29a5522ea9687af0f56522c3de938920760204a32950f2456436aa87cfc720f5323e6458c8f28954e26146952cab2b1eac040935f2331534e86d87ab21ae058c9cb94cb29a5522ea9687ab01025194a4587b12b2a4fdc90c8f6d0f764e242988ddeab2b1ed4aa590a31bbd522e3d787ab01025194a45922ba1f6432479793c58f5239cc9e2548baa5a0a64040946521b63f1c8dd8ebd0f663cd4810948aaaa71ebc2578e5920f543763d7907b24223f249cc919b1f0251ec3dd5465a8ca564aaa5c29906160dfaa32d4652a964374aa9922b2b2a1f12915c7b3033649b29c6d38d02b95606ac08162aaa73a5caa550ddaa96519486e81352aa64e6cac94c41a5da1eba998c6db2a415196ac987b12a9654b4246946526621ecc1b38365188203f4a2687b11f3e04ec6ed922b1f4a4fdca874c418f6251346205331aa964cc42468f9725c243b49dc5331aa961234998954521da03f407a94650f6254b4aa6856d23fa1f1482a8ed3056a4f42aa6d54b091a5662aa2d52d2a96519499887af01f61ea4a65848d2a8a553491685970f8a1ef495e91fd293635cc976814d28694cc6aa5848d0c5a4cc487e815ca66351941b8952ca8cb1ec4a3287b302764cc486a8f06a66354b41a58f078f6251943d9813b1e0e4cc4aa5848d21da332c7cb819925c1519678387af01f61ea407a94cb2a961ec4a9694652a823e5c970905706161ef41e6913f1dd1415e89f9056aa831ebc07d87a901ea532ca96828d22ae0dfc3de9541079a1cec7745465aa96123478380fd27ee3e94a324f07aa9612343d8862d1e0e1ecc87e8ff09e0f552c246862d1e0e43f40ae4f07aa961234a9693f706923e94a32ce252782165c3e292bd28c94cc6aa5848d0f6218b4a96828d266203f478387b302765134977837f21aa3312977c7b102aa4bba783c7af01f61ea407a94cb1e0e38942cb91e3257a13b498f90db2a820dfaab2c7af26ce41ea998d54b091a18b499890fd02b94cc6aa5952d0c5a1b5c86d4ccb81fa331481693a9199648ac08a8342aa9753843d580811c62552ca9693312aca532c07d87a90f5e4d9c83d4e6ba7ee39aaab2c7b30f5602047248ff127ee1ec473587c5026a508a998d3312a5a1ebc3d5808101f61ea49b394cb20f54cc63d580811c6254b4aa587b3266239240b38ff127ee0d243d88e6b28223a3c3e28f6b06c255947698fd51f2e432c0c291e5068612241bb9176aa97552ca7052a1a5421ebaaa5c7ab010238c43d580812a5a552c3d793030f624f0ca6580fb0f524d9c83d53c38ace1ebc040952d1c923b5c9b98edb06920de41bd94111a8e39ac3e293c3026a0d0ca118ed329f235e472853c3a35a1b2c79a8e851b5a4772981c7ab0f5e0204a969303299603ec3d4936720f54c0eaa587ab010254b472481671dae0d2c1bd926d227e4c0c3b4865b278645da774cee906161bf4aaf87bca0af415c1bf554b8f5e1eac040952d2b22377caa587b11f2e48d46e794671c921ea4a65936720f5373ea9693f706920dc47478f6b1fa954b6a968dcf1a5a4f2c3d5848d0b2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bdc7fb80c1001e013ca3294cb1bb954b63d783b9228a54b498a921ca4f31ebc9fb8c570f7a0a2c10c8e3726fe44ccaa98dcb226e0e2c63a8345202e4e9c8c88d530a6e5154ab0527da19e4fdc62b927d0f6a3734a1692bd246e1eec3d8821f25d249343e28f1728121ecc03d9278a49b1ec4974870f1d1e3db43148e7f0da24bec9268766a4f31ebc93c875d1c764c5aaaad3f7285a1eec3d787bd2aaa4ef484e87a8a4fb433c9fb87af296245cc3ae87651cfe351c8619317262a38ec6af91dca19f387c60093f718221eac04090cf0f2a1e143cc87c528a21ed455f8dcd2b1a3b7c78b927d033e1ebc3d98a870f62297caa987bd25763f2490e907b277e1c84acb52bb98ae1eac3d787bd25761ea49bb87bb2032273c0408929174e291c97d827b050e54b473993971dfa37c470055538f5e315c040828b04324dfca4a955328de1eec3d486db242a016c07190dd189e37c2867cc570f564fdc64487bd0f5e45cc3b28f85292a3f243dd86db259a4db473a91f521a24fe486791dd1abe51b29fcc7a9095e4fe298cc6db2ac642843d890d12632532c26e4c8998ae0a2c9bf9495249f4b343dd4e71850e39c2ac6c7b5026a3e229fed3fd0f654ef69fb8c5727060a2c9de825118ea351cab0509fa5624ea2998c9f52a55560e4e08d9e9c23128470887c2ab2f1f0c3d89363242638ea708ce3b1ca2484a9b1c71f0d8e1b449b1552daa5a1d043af53bf8f62532c25893731b5d519678e92db1ecd54b6a9687ae9c032ccc3de89ff0f5e51e46d28a571d3643d46c88f1d20f6478c4ae83c709ca38028ebc7430ebd39ae6288ddcaa9f358c0a19510a5871ec469c92c2a9171b1c36895489f8b1ebc7e293a11c7640ac90e4fc59f8a552262bcc570f2e1f0aa51cfd51d46528a8a2c3b92a5931866308fd4aa5b54b425884a11cb6451426f552d89ba41e48a24c5798ae1f0a9d1c7bd06164e8a86cd0d90f654a5e94b8fbb231940ae7e482972055315e3d78c571f8e54b2815c3d11b5a3f247b38281205554b6a96948b06161ef43d7943b20f5522ea458c572a9e18b473590c323ae519482d87b1277e384482d95970f615196a3286d10d8e315ca45862d1cd6430c3d9815d29964842708ce1123195196a45862d18ae553c73590c31ba24b5c7ad87b102ba532c0b1813b19061eca8ebd48b0c5a39ac861954f18ae1ed48eb8fbb02c539aea45848d2a5a39ac99e87b12a9e4efc3ad870f28ca1ef4a8b87a9011e560aa32d52d29161234735933d2a9e1ec4387946526624efc37f909f0f5e121c14c8fdb0f525634257924e9cd71ebc735948b090e322295dc4af079a41ea644c6d10d8e1ecc742952d19121ef495d82992b114cc673586db0f761b5c80b8c572a5a4cc41b0954b0f7a545c3d4808f279e414c769821f06894cc6aa7948b091a5194735933f0f621c3c3d786d10d8e315c31687b30afa4cc49b14e6baa5a522c24394650f5e4f243d4808f27ce1ef462b8e6b1f923f1c83d4e6b851a54b2641c6fd2421553e3e28c572a5a553c1b0828d06fd553ea96948b0f661ebcaa786d10d8e3a1436d87bb0c5a320c8618e6b1f4a1ea464493a29cd70a34a964c898f661b1c3688c891cd5553e3e28c572a5a553c1b0828d06fd553e62b946529161ecc3168c8321863d6c37e94c329960572641c7c52916123464191ef0f65320ea968c57291612343da946519061b6c3dd86d10d8e121c3d787c50c5a553c1b0819b2a960dfc3de8281052e3fb4a8b94c31ac61ea471d8de3011e4f3c8299486aa9f1ebca328c830da21b1c7428c572916123436d87bb0f8a4cfc243954f24aa4aec63e554faa5a315ca45848d28ca320c3e2933f090e1ebc14c87bd24ab1b443638e850f6218b473591e72a2e4a84a61871b0dfe4f743d48dad24aa133c0478f6722b6114c67b4c838f8a522c2468c8323de1eca641d52d28ca522c3d793c90f52023c24393e70f7a320c258907b051a3f22998d4c329f2456c92a4c83aa5a5194a4587af27921ea4047848727ce1ef43e2848d267e1ec431693591d0a320c7e491dc99070a34a964fa5895e4d9c2824c578f5e315ca45952d27ee18b486d8d471f4a4efc3d8933d0f66320c998830b0f7a3f2495053319906522c316952d27ee351c86d8fa5277e1ec462b933d0f664cc43dd954f2186513479a8dad254151363d7909d25421ea41e893a2aa9f522c9fb8fa5277e1ec462b933d0f661a34ab94c83851a54b27d2cc570f8a3e948f787b29f4b54b41bc948b2a5a4fdc998862d1a8e436c3688fa519061eea7d2c28d2a59320e3d78e851cd64e8c95d87a89cd7479caaf533fa67e1ed262bd52d291618b462b8e6b0f62320ca32848d21864fdc99887bb21b61b447d28e8f06960d243d7954f0f66513409d94e9274a059c6f88f5309c60eb43d4803d190a390c83d8fc9226d321679a9273003a32146468eb4a9d33a5ca454c578f8a522c9fb952d1f4a0d2c62b87b306c253a40cd90371f6a38a2a74ce972915315ea96948b0f8a18b424690c321b61b5c9fb8fa506923a5c9cd87b1033e315c7698fd506da53a2641c28d2a59522ea4586db0f761eac040952d19061ed46e687af26be3f1c94690d706161ef481d907aa51b1eac040928f02c6312c3d782811d62452c3d4936720f54d7e64187b50f5654b43d79465291602046e686d127ee) (ReplayFast.packedGroup 6 0x3ec3d494cb0f5e433c81f938d1baa1ea462b90cf051a48c482087bd1b96482c8ab503fa07e433a670c08119c21eaa81fc7ab01024e328c2d0cf0f5e4a940aa80fb0f524d9ca65907aa54b564c3d792a51c921eac8c2808f21fa1ea424284af207e49d491f503f98ae433c146903f1b5a41ea6eac08f0f521ebc62b90cf051a0b0491082230f7637541d782190f7a3f2492392450952490482891dc99c3023c3d4807b01261ebc62b90cf051a3f849d982c10f76088c6ea83af04321ef47e49247248a12a4920905123b94616952815ca3f30c8c8d352a5ab264a943cc90979b6602043d5808f0f520eb481487af095e43f424290cf27ee315c14690db1d1e4b3493a8d250f760b046e5903f212e36b46bf8c9923f246146708d650b561ef418594c8a54b1e6495252059f9250e68ee907b09623a14a1c52a58f5e433c9fb828d21b64b3436b84d90f764a9462784851c8643b49024c4f9e6a36b483d51a18f6605140a191a0a8b71e8c36b90da9fcb39243d54fa798ae0a347f08ee729d640927edd24906fd47de7608c710f561ec4aad94ef1f3e045c8fb4e1f8dfe19743ae54bf8f561ec4aad94ef022652faa28d4511c3d40ce8198e1ea25b44b470f540998ae49d436d94089fc73f8c3d953a78f564f243d48c57051608649d3805b1b963f6c298852b01c635ec7d394f8aac3315c3de828b2ac242743d4805b01c6310c7f294cb24221eca7edc7ab27921ea414593a71fb6516c29b8d5f28aa13348f1545b8f56315c14593a71fb6016c15e80e30a6e516c7eb938128a9484e3639212a93718c436d8dd098b7315c14382570579563e2b3958ea51f1ef43318e769feb402c7fa5409a8121eea867cc57219e4a3c3d78c5b1f8e3eac3dd821f29361e143e294091fd231c403d8c4f2a19526e62b949b251e316c86787af1f8e3eac3dd821f0f6a373495e8db100f6023ca0487a927920eb436386d109c648443d9933d0f62396c9828d57200e403c6ad8fdf23c136c6a4d928f18b6433c3d78fc71f561eec10f87b51b9a4af40b18c4f0f8a4c5c3ae87610dfa36c2627cc5728123fa496d8c6b189e4c2c84480e298b75634a4dc7af251e52c43cc90cf2936532c62d808f0f52507c86183ad1cfe42ac8b9541f98ae1ebc94794b118b637543dd821f011e1ea404080931b66433ca4d879921da0bc4a0f833d067e33048748cb9075a45e48fa937f1bca388262dd0cf251e1ebca58949b29961e6462b816318b63eac81e87bb2772165c10f81b323c63eec98b87c50ec250247bb854f206d316e867928f0f5e52c4a4d816318b6532c3cc946701fa43b4820941f1aa21eec178833f1da61f147dd93b923c9354694787af2962433ca4d94cb28ce1ea46a892310f79354694786310f5e1e64a5890ed283e433ca4d94cb28ce41040b1915b051635443e28fbb23ca56648bf8dad242e55c4ac0813b1a4e46549955571aae21eca8bfd31101c606148bf541fa9621e64a0f904ea0831ea4111821f04321eec3de8631075e16741e6923f2082477c8c186c50d9e358491e549b8f32315c0ae816500f637543dd821f28121f147dd8596a7fb1ce439d93fca51f1ebc86787ab01020574a658163251e1eeca4d87bd0db648c483d8f1d0f5236b47e494d51ecd526e86787ab01020574a658163293638da995c7a926561d74a4f846d19f5523612c94a8aae355c4a464e3798ae020414582191c6e0af46e580e304b255728d0cfb5234134ae31887baa19f4fdc62b90cf1a561ed47c4958d066a37343d792bd288648dc3c287c51e2e067c8a2807b011e502470587a8a28b1ec43d987af18ae1e143e2914529964c5c96d8fab23c61d7c8eb87bb1abe1554a0493631aee4f24a2784e119661ea401e8e5b233653140e787bd22d20a2c62680e2a28b1ec43d987af0f0a1f1462b816726e653e49b1914527921eeca048c511bba511425892c31c7548de3da8dcd257a48dc3d8924d25d21f1478b87b328061d9473f91c323cd510e70f90cf18ae34ac7c489ff0f5e1ed46e6958d139e0cdc19a8abf180230445d38a471c0a1eac49492c10f0a1f14a288edf1e2e510c0cf87b3150e31ac637940b0f62297ca3c8da71bde35ac80c8ef71b4a555c83689c11b0e295c4fa89d71d363bb47d890f514a637dc6c88ee31dde451c5808afd22162c5ca9e911b224a44bc835955121e2257484e94809ce33dac3b68fd49a5734ac3cc93f71ce21ebca5894031cfe430a738cd2b0f324fdca01875d0eca39fc98a8f5b1a8e32268ee86d118a7329c6294d2b8f324fdc62b87ab01021ebca01875d0eca525498a87bb1a564db436d92cd23ba47d46af90d128d934ae3d5808118ae1ebc9fb879928061d74a4a87bb262a1d946958c89259a41ec3de91f51cea135c71f93f8a51f315c3d58081251e087ca4a825d189639c29c2d385233d433e62b90cf24fa1e64ac687af24f2023c3d484af2792545c84e92db24ea51043de52799c3e49f43cc8abf0f0a1f1462b87b51e2e2a1c6e6819f14be291c7c489ff0f5e1ecca3c8da514ae3a6c87a8d911c0a3bdc6c3958d139e1ec480c906d13ea3bb45298ee31dde451c580910b034a433c09981391dbe3004608879528a24fdc5d392792a2e1ea4a9687bb1612087c7f49409162a31aca4090f71b4e37e47ff8e031382275c7d88df715fa2c445969047161a)) (q (ReplayFast.packedGroup 6 0x3b443e294031fc2426479a54b398ae119423085050a9214927f0c0810f563f847af92210f75413e3ce87c318ae377c7cb8e250e021ecc88c904f1e6e3c6c3dd87ab010255b464a87691eee52ccac6917d29124ece6d6907aa2fb3a8c8be54b38f86377c71294b30ee21a3c36b86faa09f315c3ce87c30e02389488c9403209e3cd46d6907aa233119483d504f8f86315c6ef8f9701021eac0a8807b01263d7c82787bb22324ecc7d39220987b3ddc3b4500ba2d620dc7b254d589121a6a7b3c7a91ece535479a5035a06a1eca632c53322d545f6647917c9c1338247554e7da5f60dec3ae4fa7a5623a943e2558d8dae434a62bcc570f85433e36c84dc98af315c867828d2b1a47d47d3884b1cfa1eea7d3d58d219e0a347d380811cfe1eaa7d3cfa718ae56348fa90cf051a0b0c15e8c65201630f49bf8e7d26fa08843de87bb1d263734099833528fa466486887af18aa322c61a87c71872525c64d934306963f1c78e53439ac64d0ca6584dca92f0a341108c650f8e30e4111837f251e0d2c3d494971cf63d5a61ed5932017315cac691f5219e0a3415e82230586402c9bf8e7d26fa1ef43dd87ab1c7a434426e90cd299605749a1816727ee0d2c8ad8c3d1f6a3c343e2878f1f764db498c8d530f661ef42cb846708b23b3c8a6874729bd402e7d38c572b1a47d4867828d05860af4111900b26fe39f49be926d0f7a1eec3d5947d1c7e46648a887a90b3a1ebc7e4919f270a35dca658e4902ce4fdc1a5816b1f6a1ec43e295638f1e558a7d3d58d219e0a347d380811cfe1eaa7d3c7b5219e3e9c3d8930d0f3248e2986c7af18ae433cac691f5051a4c347d387b11d4e1f14a7582c305364dfc9be87bd1f9253c471e84c71f8e0d2ca1c4fa7a61a315cac691f5219e3e9ca6584dd29e243449dd87bc9f4f1ed462b958d23ea433c14682c31f4e059c3e28fbb24354c363da8c572b1a47d4867828d05864c3404980811fc21eac3e2878f1d4e377c7128f970ada3eec924909ea61b315cac691f5219e0a3416187af261a1ec475387c529d6476c3d9836124e60d2c1bf92a526fa532c7f25273851a3ed4939814525da059a8edc7b51d4e1f143d78c572b1a47d4867828d05860af42b391db26fe4df410f87bd0f764dbc71f87a9207e16741a58fb5187a4d0c23094cb20114c363d790cf261a1ecc7f8905d29961ea49b3907aa61b1ed462b958d23ea433c14682c3261a3e9c3e2878f1da14c36a658c412619563662b958d0f5e433c1468c4319c201ec040808f0f561ea42578fab243e1eea89bc84f242533863d78ce11f8e44da6e8c7851ba144deac690cf0f5e310c62b828d226e1b1c36d86d124ea1eec6e58c5b243e53c4ab0513798ae4a9414684dd20f653c489b8dad0f7a1eac071913304b239cc65094d699c3433c1b88c43a19e0a34621837f0f5e3f1c9524c4398861ed4ac687af219e0d2467087b1282236cc03d8081011e43f43d587a929ee4f2425783ad254a405c36886d724ea50242719029068a1f1472d85370f0a1cdc8115411a19e4fdc67087b124260d2c62b87af051a50447e286d124ea1c7c1608dcb22da0c2c95287bd1c223f248ee92a1214a50e48758d5f0f660a6c64e829d0f8a469494b91caa2db315c8678fc50db61eec14692751b960b043689411109a405c9fb8ce10f62484c1a587af068a1e143e2940905360e2c8b695609f8b433c1bc8fc50f564fdc867958d19c21ec474087c52322310c3d7828d226e12c470893a70f7a3f2490e91ef0f6544de14684dd29e244da7e2d3f7219e33843d88e810f8a484c62b8c43051a52546f087bb23de1ecc7e287bd0616554aa08d0cf27ee33843d892130696315c3d7828d21b63a3c36d92750e1e1eec1608dcb0f8a0a6ca0884af0f5248149d1541199c21ec486793f71d1e1c3c3e290db0dae504462b9275051a0b0415e8f6b06960d24952948b068a0e2ca514ce198861ed4ac687af19c2020404787ab0f524f2425786c70da249ba670cc43267e1f143c293f7219e315c621933f0f8a338463187ab1d021b1c3d7933d0f660a341bc95551f924a82670cc43267e1f149fb87bb0db63a02621c799219e310c67087b12126516a670cc4319c21f1462b90cf051a15d4387859724921eaca4a87bb0db64702a2dcc4318ae516c867828d02ba532c8dd86db24ea1eec6e58cb1243d46eeac690cf051a137495291bb0f5653c489b51bba8b646ec64187b298871ebca2d90cf051a0dfc7e392a499c3338462190cf06c21ecc1af958d0f5e315ca2d828d27b21ec49cd92490f5652543dd8fc70db61374a69825921a14f6686783610f660d7cac68c5728b60a340ae94cb27b20b041c08c83202e1b5c9528344990756348108c831eb54f6610f92750f7613747d593d929dd310e3d7945b219e0a341bf8fc7254945b66b19439206e36b41e683d12a9245b4a658c42a8b71e64a2d50938102424c87e545b98ae433c14687af28b6425c86d9411230a4fdc96687bb24ea372c7478f6b1a8e0d2c1bc837126f60d14865938d28e238ecaaa87371f921da490e94390cc64362a38d471189d4e36867837106f2315c1469275057a1b441a5834927ee1ebc3e294a326ea0c6c7428741235e55543b485c723b946163d5879923094a9618594f10f79461686793f718ae4b3463187baab1b56343cc9185254a) (ReplayFast.packedGroup 6 0x1e3cac2545d98d631e47f3539da73a5172a0ed41d0f5942c63e18f5b24ea42c2894cdef198e381c4fa8eed14a63b8c77791471382275c4f893c7149e44a48918df715fa369452b8e9b21ea364470291071b0e2c04885934721ee36f4a9e8ec51e8d48066d5876524021d82745cf4928415076848941caaef1eac82787ad090a1e742cb4ff58ada1e242cb4da9896236a29ffd2fb0cb60b148b78c871932518a68fc61d082a5152688c45d1eca34448bc54998f56413c3d6848529320f241fb83ad27b63df47b28d119a22347c9ff4e31803600647c04eaf8fc2058a8f6c7af20f60f4410c87bca58f021c0b04fcb8f7a198c7e551ffaa1247fa679ccf3258d4fce9f991eca84b532c6d994249be31ea40438df09e931eb433083fb230d3bc63d686511de146866999188a87b3eec3e2943d0f62159c8d052cba5961eca7eccf971f6a1f142ba8fbb0ada4ac47ec8f489cf304fc3d8543d827a50f2806c7ab201a010c73c52658f5a0f2c9324cef9f4233bc78e554f8f5a342468683ed27d5431633090c49dff1ea401980131dfd4c4e1e483f71ef95176a2e93129f431ebc1e891dca73b13bc9ce534796024d1aac8c7992b2140b63d9902d1f42553a73ed3f71cf954162428c9723913a962b684890b2d346e9078e610585398e8488e631a3645aa927d1f504ba493aa92c3ad007a1ea29dac149276946c63dd8257042a070c7944ed983963b62837d06f20d5432e1d683b90f521eec01e8dc6a2e727c4aa889d89d2f1e44ac24f23a8ba3c8a827d04f0f3e315c74b87c30e0245cc86591b10102549409a90ed1d4a54146ef8ebd1d5e38c47fa8e8f1ed6149cabb8e8b0a4a385c87c903725be55a43dd4e179c2e559c74e4e8b98ae1f0c380904f0f3e45cc74b87af0102549471891b1026a3af46ef95051d4a43b486594cb0972129c7458d410f524fc491c803327ce385c3b4816922fa1ef46af902b1d413a2ea928e970f5e315c25c94cb22e61f0c827879f21da1c040408e8b0f7a366cab487baaa4b3a5c62b87c30e021ebc04091b1209e1e7c8b990cb24324ba425687bb2a4a1b449b787b318ae12b438080812ada1da48f18f771abe42b487594c7206e47ac739852501924b8c758909aa6df1f0c62b904f1d2e46c43d784ad0e0202043cf95250da24ba490851b1a3621eec74b87b126de315c3e187010f5e0204827879f22e6432ca9086d10d8e4c5caaf87bd042e0c2c14c93992085557eaaf95491eee523c3d95317a6de3a5c62b87c30e02020482793171dc946c662b87c30e02413c3cf9218a6df315c25687aeaa4b1f0c380879f1e16549426e936f0b2d430e80990c3236145ce62b87c30e023a5c827879f243202043dd87af095a45cc3de82172a4242c41858dc2aa431f0c3808f0b2a42434a8b9cc57209e1e7c3d78e970f861c0482191732075434e86990fb1e5d43e67bb90a30ec5430e0e787ba9d2f413c3d5848d18ae4b8c3cf8e9721963d443e187010c5a430c2928d4721f24c5c8ad8c3d2af9370e6e18c949d2f413c3d5848d0f3e4ee474b504f98ae1f0c3cc904f286e1c04715937d18c61eec3d780810f864b3436d91f51e5e39cc0928fd2a09f4df4715828d0f5e413c3de903b2086315a827cc57209e38ac8a99133202e43f2a1bcc570f8638ac9be8c630f761e64a1b537d8f5e315c3d592e30f8638ac146937d0f861e643808e8f1ed6374c3d584ad286e49d429287bb27e20af48ad8257254a3f6c929837f2356165c86591fb23fd35063e187011ba6351c6a08d68a24f44a48938a61225e40646ce51f7a3ee51ba715ce2b0f321f0a715c7af18ae38ac3e1870122e652543dd86db21fa44cc3de903b20854fe63d483cd27f143f68fa8dd29c5738ac3e1879918ae1c043d594370f76087c8b982bc9c571f0c3cc8c570e021eac8fa8e8f1ba652bc971943724ea1eec12882570f5e52c48b984ad1c5643f48b582c10a4a165c3d48ce31a4a14cc7cb8f850f7a016c9c880e29c3f072c80d4f859f0a387c6b251aba3563a3a913c309244d55be6fb89c12add413e82787ae9fc31dcc3e253b3899a46da805d00b0f55500e1b0837ea9df1eac73994eea09f315c256904ea5d74bac3e1504fa09e41ec62b87c328060f243d490c90dae374a827c79d18ae1f0c380904f276645cc79a504fa8061f0c6d98081011e1eaca5d83ad0f51500e62b87c30e021e74a01904f1fc23d1479a8f5f0b2e3e34282846b262a14942a587689f1b315c2a4854f0a4a11b43b44f5f98ae119423084670a0a14942aa87689fc3315c3e18701209e1e74a0180811fc21eac3e28f5f0ada3e343dd9513241a49266d6907aa09f315c3e187010f3a500c82787b3249244642c394f527524c4407180c9018631fc3d592e31ebe1eec7eb9337270611ec3ae943b0f7931fe75482bd04323c743de53a99b5a41eaa7ad2490f86315c380879d28064b6c79a5119a4921f0c62b87010f3a500c2cb911925b63cd2924d04f0f86315c3d98e5f0e021e74a018081011e1eac3d4815100f63d7c3dd92491fc248843e292db0aea4d4c95894f4a493315c3e1879d0e0202043d58f5f0f76024c0a8904f0f66397ca0185972962492491093a918fe492c9c187bca09f315c3e187010f3a413c79b8f1b0f761eacac680811e5e43ec36b8dd2a09f315c3e187010f3a38946ef904f2966))) (q (q (ReplayFast.packedGroup 6 0x315c3d887b30a0e1c042928db325c631cc72e921120f64b6c368919b073a11ac7b3522798ae12b43d753b3a7663d9274fc9b71d3e26e29c7cd351a724ca2818cafd22f931ce2b38c72a9e753cc818500da01a1eaaac7d58f0f69405668390149fa71c043b24f4b8cb61d7279ad2fb05121d72a3fc4310f5647d46d9947ea2bb413c3d6865b22b942c639d830b0ec1506ea0d87c2a06312248185243a4861f0aab5c7872ad54dd636b937499eb04d467a507fa0fe1f126e8cdd10f85484e90987c2a937526c3e152c39a6a4b0a96bd2d70f8538366848e0ca7e74fcc3d94d1188ae3442ac8d5910f69558eab187c2a95f47d4a574de79bce315a881d04f220540566859014a6034064ac15225890a3e2a80dd01b05893e263d5871728ea5422788cf111f12198c3de8795231e070495e9577238e4892788cf890cc61ef48fa821926694ffe76387a90cc64ffc8b34f898f2a1eb462b87011f12413ca0387b3231a4af43ae8769260a1cec89f87c51e224c042928db321620a3479a5407a09e501c62b4f898f5a315c3d78f890dae3d2c7e98fc99b5a4bec62b8fc9262a1ef40408157271e1eaa7c4c7ad026a413c7c451c7842a097499a5095a3ea10dc7974c93a3a245a46499094a58f413c3d68485250b493c7974d979b2e4a1427091b90f52532c8ad92c69b2f12fc6cb8e5aa17f1374a1890bea15342a41bf55059f6a358c1b48e4aa02b405494487aca16336b47a55499a57a066c853542da5c6315c3d683ed0f8651d430f9242a5c70fe497152638f5a196c67652e3a5c61eb2972cffd0f65449e8fa8f5aa2e73b8c88a8a61149e40648b993c6aaf737fcabd9126a0eb1bf43b253b78f564edc83a861928e9406e80d8fb4a87b3fa46b1541b8f560ee431884df283651527f5c7ab0f86341c1fd862924053ff603e8ffc9a2b349468a54dd8f0a1f143cc87b50f2e213c3d694dd026a42743d4807d1fd650f43dd8c590f62067c8c6543d80fa1ebc6d9821f1fd23f9ca3182770f7a540c78b87b29fd74cfc3d88c590f76087c7f54c598f5618c436d83b923223164a2a54dd8f32463a9e6c21f04321eec9e687bca4a7494c36886c7284e5372a81c7ad0cc61d7c7fc85591f413e566258f94a6033974980503d82ce05740a183491da53ab67ae8eaca1db43b43e14f6f8f8643b682787ad25da1eac82787ad090a1e642cb8f9721da3dbc81e95031b660fe40b3815d06920d2ca1e8f6b1eda494c26c8e42aa071eac82787ad090a1e647b7950322f2136c7ad5503a09e1eb481e87ab090a540c7414f279efa3c9c9724f6fa07a1d5c38087ab209e1eb424293f7207a325c7b791f50c621eec17892630eb6461a7b7d3f70f56413c3d6903d192e12142cb916b22f2136c8e08c651a4a1ec47cd87b30eb63dba81ec7ab209e1eb4242903d0f32544ca1693f729321ea407d90b10f7a1bfc7cb81352a0a471c97d8c970f7a3dec3dd82f10072489c930812923ea45e4a8484d70f6241ec7cf83052119471e3d480fb026a1eb43d587611eee325c7bd918723921eec6d6907105e200e40e291c709b6432c913812918be47d473891c0aa0b413c3d686512a0a1d82858c7ad192e5452a16c7990f5640f409a904f0f5a3bec3de876504325264a1687a90f7603ec1788039038a04a493091f521623d6c6a39519060a32246d68cbeaa0b4fdc82787ad0f5634cca824d8f9b1e35a2784cf090f793ac688d8ef926762a22ab7d3f71d1d4cc65838e051dee361c703933114ae3a6c87a8d911bea27d47768a531dc63bbc8a3934721ee35a4994956f24e146868d087689f0718c47c14ddb853609e41604fc18f56413c7e0528f844608649474d2f9aca34bc6998e86a5ab1c3c37e86ff0e1a1c2c96a8e4f9ed61c043d8813b0f32393c6ed871b0dfa4fdc82787ad1d620f243d48f9b297a041492b4eb18f621c049fb8eb11f354b5682787ad0f6615b4742873b25a93ac6a65907a9e3f1eb478f9186a98f185c3119340a5574aac3e2556d8f661eb43a4844b1d9e46d46d9936aa6df40644e791289b374fc4523528992864a244a0547380f251ca750c6ff0cc21d72973c62725cd31c63d58c711b793f865cd8edf1fc154ee57f8af7162a54ea815c7bd050608540e18f80a2fb2c4c58894fd15ed4f9e3d691c90caa55a291cc7491d9d3a7613e837e99370af41608c9b1d51559e62b87ad22764bb40ae5483a09e520aa5fc7b3267651e4aac4c718f5631c403c94bea3ef1eac10c91f6a9831ebca60815ca5e71f0c3cc92f2a84f0c2ca1352f3a5e61ec283fc29b20fd32d665a8aeeaad31eb46b2864b27d54b7e8ad8164a4e31eec5838cb724e141be6f48cc71c0e27d477689c113ae27c49e38a551dc6445452f8a51225e4ccc837500d843e09748065559950e37a46638e07266227d47768a591382275c4f893c714aa444c87a8d9120be441c6c38a4f222a3bbc8a38b0122164d1c3d88a6126663ec46b59558a06f390c3d75031890a40c4a1f87aaa69f358ca31934ea1f348743d78e3b1d6d4d3e0a4934e9c2f1f0c38b861b232148269049450a5a34b443e14f479ce23db26dec21928dd551e88d91212a8d50fe754943e98cb31948e052038f8645aca8485330dfe3a3a805c7ab0f8618c480586d5240551d61f69474a9b70ee4a6d54938396095c80d55078f560f0ca839492ab0b) (ReplayFast.packedGroup 6 0x44ec9b391f50576408483d87ab1b5a0f241e887a90f7a3d8c95f86fd1b8248449cb87b306ce3a72906d2cd235a04d4a8c92a5241a1f0c83d87ab28763914a0087bd0e020dfca4a8e5904b208643dd87a919363f0c95f913d1f5b4e5c7d6520d8f863eac3dd907b1b5a3914846920c9b1b1eac3e490c11b1a138a966cf9f2a324a9482787ad1e3a1ef496682890f76423483d4f9f8f321f0a9b3c7ab1e5e4afc9b351ada35a54643e193f7209e0dec1bc87990f5a3c743de8f9f259a1eec10b939920f54b3690c92cd23ea44d27cfc1350f863e7c3dd90591f861ea27cfd519209e1eb478e87bd235a0dec7cf87ab238e546c244913a9f3f546482787ad1e3a1ef40d981350f86053c8d6879906e2457c86d90210da255f28f6c4dd22f247d4a0b51adaa3204d43e191ad1f561eec82787ad27ee1e648f693370eb947b609a9519235a47b482787ad0f864fdc3cc94b123ea3e7c8108e8f0da2391c33086511f121ec4993926e9c8f1f0c3cc875ca3db413c3d68f1d0f7a1f0c7d587bb27ee1e648e3875ca35b413c3d687c30f564b3c8d680870f520f2483d51ad8f561f0c3cc93f7249e3cba967d2bf259e41eaa00d13528021ef28f5c1352a32431c8f591ad2a324b6c82787ad0f3a04d40d984e120f6478c84e8f1d23da1ea43de8e4723ea1f0c8108dd323823d6c37e92111ed64b549fb8331066e1ecc3e291e91ec63edc9848fb49c8f413c3d6879d057a0afc99a8e4719223cd43b08d5f219e396c3d88339275653ba867c6fd0f8546b682787ad0f3a04d4a8c91ad219e47ac27087c323823d6c2988e4f0dfa530c3d951eb8dae1f0a863d0c70f85433e09a9519219e52e426e50cfa3ea413c3d68489290604d4a8c947f2a2a461c3de83c90f520ce486593770f7649dc86752f1a5e247aaa8dc25d2a353e567ca8d62aa3306cca8c81351ea21f0c3cc904f0f5a1ebc71992fb2906198c330865118be1ef48fa8219058252ec9278f5b1d1e1eac7e084d522f251546929474a97712bc3d494cb27ee3b5c85d92dd012a3edc7e094490f8a3fd43d94e338f5e12bc3d484b109421f0c3cc904f0f5a532c71993f71dae1bfc85d816525ba025403e8fc30f563f043dd95132a2a087c7dd87bd0f8a50f486494bb22d6135463291c10f62349467793eb0f6538ce3e18799209e1eb43d787690eba38cc79e8f5b1eda432489a87bd1f42357c6b4946d1aa651fc71e84852a293cf63e18799209e1eb480b8e510db6357c39b87bb1f4247743e293cf22961ef46d694272a26457c10b81c51e7a0d1474790011d1a09f476994b7190e4d3a719ce330f861e6482787ad23ea52bc7ad8d47259a49d472891e70f76357c39b87b3279e3e848ee87c51c5e3a8c6308dad284e40f47b08f3caa331f0c3cc94cb0366546476d8c771f0e1da47ae8e230f753d7671987c30f3206cc7ae86d526da50347b586fb06621dac7174e238366532ca8c8edb0f5e31dc7118ca7095e1ea2653c7af1f0e1f0c3cc87691c661ecc82787ad29964ddca898485194e0f443de8219095a3ff2653c7690f86329c8ee8f4923424d346af8e089ffb413c3d68e471c8a423412b922106f23ff47ec4e238f861e640d994cb2a323b6c3d78c770ed23e1c82787ad235a12bc3d4904f0f5a122471987b31c4631ac6378145259650948e44e239c661f0c8648e23296e0acc7ec834b012a3b6263bc1b32996546476d87b30f5e1f0c3cc904f27ee1c0476b8cef02ca36cc3d8814518ee1eac7e0957724ce3a5ca8a900b0f521f143de87bb012a0864a1e90c91ecd50f6a34943c98ef4fdc96e87ae9db71ecc3d787c30f32413c3d692fb2906198c330865118be1ef48fa821905823b6c6d98c77289209743dd8f5d0daa1c048e0947325aa35c2a24d1f50f321eac7e0916b2a121ec4a248cef295e04ec7a94cefa7ee1c047cd4edba3ea1f0c36b8edaaa331f0ca6581b32a3233bc90e833b1a861b5c76d4d43a9064bec1608dcb209e1eb433187bd0f861e64a658c771a8631cc2b687c528d23ed47a78c45295e4fdc38081649a87413c3d686630f7a520c3d787c30f3255dc2cb825d08c61eec65391dd1eba13b46a18753245e01e4a37521d99de54643d787c30f32413c3d694cb243a440c19d915d2aee097412987bb1eba1b548e092d5010e42bc3e287a928d23f2a8aecdb30f32413c3d685870ada54548c391c90f8a1ef41e4855128d21ea43b08e451b96518a881cdb30f32413c3d691ad0ad615a4881915d079215443d487690dfe021c3d6848922f245ac6678f1f0bc2398ca6a4cefaa32532c677833b1d4948763e186d71db53a9682787ad0f861e6475287c5235a1ebc62f921d0dae3b6a90ed04f0f5a36cc881915d079215443d487611f6e39141634cef8f86317ca8c879929960cec15f82bd1cfa33bc3de8f3505120a0c3808ed71b7e05943e28c451f6933be3e187990f5e39f482787ad299633bc1e8921d1d56350476b86ff02ca36cc63d8c452a2a3fe47da8587186e424262fd04f0f5a198c99a82190f7954663e18799209e1eb43d791f5095e1ea48649519210e317c7e193370f75546673e833b0579317ea658c5f25ba1eaa62fc7ad0c3e18a42428c9727d539ae6228e6a9f3f47d47ad53678f524d9c83d519b833e066c8cd4f678f421b5c632519ba44e1f0a72ed2e30a49489e82787b5244e)) (q (ReplayFast.packedGroup 6 0x1e64a918e950f62161c7e092e91f82021c96352e98f661f0c95f87d729961284258937325d253e46b452b58f5a4ad433192e71e41548e788920d28453c4678887ae9e431eb433183cb26813c463e2920d209e1eb43e187991e223c84a9195631a7a34e439b8c5f25aa4284a4f8769202e454c95352d59f821f0c78887c51e42548cab18c5f0f324b549684c5f8f8a1cdc69c8d3d0b0e1e6462f876925aa35647fd86f723e5558e3e187c51e421e64ab1944718be389aa23c7c51e42558c3e195230b0e483496a94470f661cec79590b90f8a1f0c96a920d1e42413c3d68489288e1ecc39d86ff1f82161c242879918be36fca00956d24a6470471e8d1d1c7e4d043d45253a4a61ecaab1c7c31f821e64ab192d525a1558e3e18799249e3f02a91cfc1209e1eb424487990dfa389c97d8c5f292a548c8504e278ed244fc8f54f218f8a1ec47908e271e22413c3d684890b0e12147e087c30f32317cab186fd1d31558e3e1870f241a413c3d684890f32558c7b687bb202e39ba74cc7c50f861ec438787ad27ee1c0474c87250f6236bc72d915b1c7a4bb40b24e998f861ec438791c10db6394493a8e5b0f763a64a354e278f861ec43878fc10f324b42790c7c50f861c3c78885871f821e6469e8d371a721cdc6ac8ffb1e424b448f9d04f0f5a1224906879918be363c8f982bd06fa0d02788c7c50b0e1f0c3cc8f110f621c3c71387c50f86413c3d684891e221ec4387914f0b0e48347e0879919e64bac7568eb11ad250049288f0e99e71f143e187b10e1e453c9fb87010dfe33cc7928d69239a1b048e08d970df647d4976822302ba0afc04694a899e71f0c3e287b10e1e34ec9288cf323c53c463e28587241a413c3d687991e221bf496a94470f661cec7958f250de61bbc67887c50f661cec74292af08aa1412788cf110ed244fc8f54cf38f861ec4387914f19e635a2a1ec2151fce0a0ca1e4cf59f3605948ad91b8aa8f276480c9550a8534b8c62b87ad1b660fdca1450659b66058283cc7af094241e26cfcda51bd2331c6b58dff1b3e27d47768a5920ca27644f893c714aa444c87a8d9120be441c6c3906b225e294488a8eef228e2c0488593472af6551c770d06520d644bc8928ee120322982758c7951e221d72954d2a9057936866d0955120d644bc8928eb0a44f06948f54f4d8a0e4b7a68fcd1f0f55379e3e191c10dfa1c547f15407a80e379c62b8f4d08de489a6f3cc570eba1da46f38f7719ea1ef49f8954a99eb501c78e9226a80f413c8c752278f5a315c7a88f4d244e478c3d787ab25c61494a0387b309da155467a8fc90ed1501ea0387aca44f1eb462b8f4d280e02049139315227647ae8f581c0a27744fc3b44f13826a3c4a6bcd0ed0f6946b636b87c2a3d748348c65501a5f65402906d20d0f5d40d62889034a41b48343cc87c2aa3349dc26e520da41a54648f5904f0f5a3c743de91ad026a06cc3e18d79043244ec3d48d31061241ec8f195992a263eac36d8fc30f5651ac87e815d02c60964968924f01f24e5c7b592d52909544e09a920d0f8654648f5904f0f5a06cc8d68f1d0f7a44ec3d48d3120f6478cacc83330f76371c9bb91f52a264084a5884e11eb6470437e85312422393c3d954b1826a48343e181b32a3247ac8d68d791a6241ec8f1904f0f5a3c743de821922761ea4acc87bb038a0ccc6e3825d26ee52c48f691f5204246c4750830924921b44908939d0f66391c8b592f125f6194486282c122de51243d88c990fc204ec6e0938aa5e31ecc3d6876123923ddc9784e4789a21f0c82787ad1b6611a4a1592e3084a391c82d915b29cd47b682787ad2a3213748f686d108d242b46af8760ab33413c3d69519257e1eac7e08fab0f7600f4a0286d1215a357c3b287610e4a11a48bc4d31a09e1eb46bc8f1d0f7a086489d87a90f8644f483d8dad1a625664a1792bf0f563eac3dd81c5275e00f481594051e76138c80b8345199239e47349001190e32e4a318d63276a359a73cc7ab23ea09448bc8f911ac650ac2978e78a85f413c3d687c31e3a1ef410c913b0f5244f469895991b5a50bc7d587bb211a07149d7902b25f63ceca0b825128c6358c8b48c511b82391aa0bc7a90f76071410c87c31b8e39a4a0b8ec705d2321ca318d6322d24ed46288d671b8233347a38762a4471ea4043825d22d2488c05e542f8f564ddc7d7946b0f761ec49688531263934c689d87a91e3a1ef47e08485010e4b3c698917b258e50bc6258dc0a2770f2483d4d79a0f6413c3d684892b32520c3e18f1d0f7a0f243d490c91af21eac89d92cf1e5e0aec7b183091dca1d8476b8f7701f239c49684f63a2f634c479787c30f5243246d68f6319261eec90c86db1b823b5c8e093971f7603e47b581052909324e3d48dad0f7a071464993989af340841e487a929061f0c78e87bd1f561eec10f8d790eba55f47bb9490aafb1f0c810957d23c54ebe17693aeaafb1bf437f876124de55f46af87b127fa4b4c3e29017275e4dd26bccf1d0f7a3eac3dd81c529060c1418491e31dca1d8475086fd1eee357cabe926f215a35a49fe87b1007a35e47ea92d3197a3aea906d20d209e1eb2906d20d259a12348d681352a3240dca41904f1e3a499c3de92db0f52455c1ba8f090f763eac3e152cda41a4b348d681352a321eac3e18f9f209e1eb481b84892906) (ReplayFast.packedGroup 6 0x34028a1cf9722861ec48518c8f1f293ab63d784ad288d4bae8358fff2aa13ade8a98eb699e74cd48ee55198db654628a7c7010f8539be38087c2a9c71c2c38694e29d331c4c84852398f66466c91c4d1d833e47aa929c16502c61f8479587a8aadb30fc79587a8a1734b9c3d45263a58638ea7e7c4f70ab246d261fd3f70a3e3abe96f915b1d5d3fde7fb8c3e9b433fdc6d08fcea5934b247e7504fa09e498a6cfcff71b3d3b867fb8ee0a6df3f3c7fb936eaa8f3fdcaa34d1f9a3e3f3a989d04f26254ad682792b4a59f4b3c7e7557b9fee55ea7c4cf891f9d4ede9db8fcea7ff4ffc7e750c5a18a3f3a7f5cfeb1f9d3c7678e8fcea38f471c7e74c5998b23f3aa6ed04f29b9506ea0d8fcea44b48947e75503a09e540a745d04f1d153c9e8278f26a2e73fdc8b95499a9323f3a7a5cf4b1f9d468682791a0a98f413ca635475a8ea3f3a81bd0371f9d509ea138fcea0e741cc7e7554fa09e553a7a4d04f1e91541ea838fce9f433e847e753e7a09e4f9a900d2011f9d3a867508fcea83b413ca0e4ef1a09e3bc2688cd111f9d41be7fb906eaad3413cab454bf9fee52fc7e751299f9e3fdc89455599fee5562944d2891f9d53cea798fceab1f563c7e74c4198823f3a75ecebd1f9d55467fb95509bff3fdc6ff4cc79fee331a6a2cff71a894d169a28fcea92352447e74dab9b563f3a77dcefb1f9d545682795149ff3413c7fc4c97992e3f3a786cf0d1f9d38367068fcea58b4b147e751c5a09e4712676d04f19d939de73b8fcea9c7538c7e754d1a09e5342853d0a71f9d5156a2a8fcea843413ca105477a09e51daa15d42b1f9d3b167628fcea683413c9a05419a09e50629f5d04f27d54ace9598fcea7b74f6c7e75187a09e461a9efd3df1f9d4cee99d8fcea5db4bb47e75353a6a63f3a84ed09d1f9d4cde99b8fcea53f413c94f5293a09e4a4a945d28b1f9d4a8e9518fcea4cf413c9334f41a09e3d0294acff725293be67fb8ef8a27344e47e7502fa05e3f3a795d09d1f9d42368468fcea12342447e75077a0ee3f3a79cd04f1e71390e7218fce9e333c647e754479e3a3f3a779d04f1de547ce75e8fce9a33413c68c4ecd9d9a3f3a7fdc3c51f9d35661e18fcea393413c8e44e899d123f3a8dad04f23694a9e41d8fcea2a70f447e7549f8cc23f3a850c6551f9d4b563258fce98bf19647e74d3d8ca23f3aab1c6631f9d3c8632d8fcea5cf0f247e752c789063f3a9abc47f1f9d48ee2348fcea18f0fec7e7528f88163f3aa35c8411f9d3a562438fce9adb12247e7556788c63f3aa41c4851f9d3dbe41e8fce9a470fcc7e74f7587da3f3a930c3f71f9d35e62248fcea66b11547e74dcd88b63f3aa03c45f1f9d466e2258fcea0cb11147e74f7da09e3df28c4d04f231142fe32d8fce9ecb1eac7ee8f64a78b3f3c6d683d12789508e2c48ec29c274f1c7098a0128f241aa906d20d0ace15d43d994230f893e6ea65943102ca3e6c8ad87b1276610b485f53b9827e058a68ad04f1a2a45aaac5d43122f13b0e7e78ec31f9e562c24293b8a5eb3f3c32d92f4a3ab3f3c82787b321224fdc8ea86510e86472494e9064a3ab3f3c82787b3212251d46b2916b27d6338c3a991d498af34cc3b0558b9f9e48347614fef99ce337c7f74dc59b8a1eea85bc70b216e4b0a813d04f1f9e36cc857902723693fde827895a9f9f413c3d65013a0263f3a647c575191d30fe6d2905f1bd2331c70389f51dda29648838d871ad637fc4eb89f1278e295488990f51b2237d46cf957b22e637b48918eef187e37dc8a38ff72b1548ce0cc91eaa18747d47404fcf9f9e430c91951658bd20f1c2459164a09f413c3da8c572336501c3e1519b8f86413c3da87850f8a466c6e64c5798ae1c043e14ff593fe3bb2652c40f19494b5e3808c570f5a1bf442784630f5e1f143d991dd25ae3a1282dcf9b0fc2416a989d3130f5949963d795230f5649943808c570dfe213c9fb92670f523fd499a8d790e1e47043de91f50c62498417887ba9af3315c3d592670f5203ec6bc87c51eea36cca678d2303363dbc8c94f7598ae1eac933932f0f514cd638087af18ae548c3d592670f5203ec9fb872509b645e46d9815c9feb213c37f870118ae1ebca9193f70f56499c3d480fb0f623e6c7fa87c51f163dbc3d74d238f66315c3d68c9727d53fd63d98c570f56499c3d480fb0f5a1cec7fa8d23192e4faa691c7ab0c3e35e43d594292326348c8b555238e02315c3d7952327ee4cd49338f750f514cd6380952324ca4fdc3de87af18ae1eb49768219266a02c40ae548d857a523416055238e02548c3d793f72906559c380884f0f5e165c62b87ad27ee49943de92fb25da086476b808d1ada0b02a41c70127ee520cab35523aa46213c96055238f5e1c049fb875b2acd499693287ab0e024fdc3d78c570f5a198cab352658e02315c3d6866327ee49943d480fb0f5e325ca8a4e159dda3854500947913e13c463d7904f0f5a3c443e187991f824834a9185871d2a413c3d684891f82121490691eb28d61eec9478ed71e5e532c967546ba09e1eb424484851f82403410f914b057e51ac3d484af071639cc26e90c724754a3e0438079011a1ea47da928f057d3a563e194230f661bf48fa825d0f763a543d893571fc61154a0752e99b7a1ef2a91d04f0f5a548c84e87a8aa471ebc788920d0f86)))) (q (q (q (ReplayFast.packedGroup 6 0x39bc72e4f498266068c8cb53138f564c4c7bd94cf1e924becab18d3d293e1ef47b290912a121ebc10b83ad2a4a3df48fa87a91b5a423486581c519860c2417491f127fd3d263d79313299e3d22954d31325521ebc92194cf1e933d249f552438f5e563c8f992a9262644143e292430f7a3e849318ff8a48744143e287ab1d2a087c7f487af095e1ea492192a9299643b4a3494631c2236b472294db22c21d046d44e118f5e563c8f992a9262644143e291b523ba498e2768553267e498a921c6c725524a8467fccff0f5d4aa698987ab25f6558c86287bd042e4aa426a9242a55351548fa92a8a487558c3de8217293e34f4a6587ab26260eb41dc9525099a1ea40e287af2b1e490c8ee8dad2ace4ffc8fa9508a48712c4862949f1a7a13b474287150a8e14546b2861f2486213c70853138f564c4c7c98d3d24021354a164f939f261d0c8b087ab1ede3bc46d6919b0e864c4ca6592610f524b8c6d994271e1a1ebc784958f09ee0dec94385649f274c4c3d5920109aa50b2989c7ab1ede431c9898f932312508c3d752018f56431c7ee920128e93e4e3d587af1f2651d472291d69f271eac685942d0da21b1c9085313a4763b227a4c7ab2b1e34146838f49218e527c37f862922824c4c6d68f65239246a48b587a92a4a1d042ab8559039e478ca6584d524c6459c29d94dd0e69508e3d5919b1fba41946b2861f28aa533cac7919b20ca359438b8fdd1b9a477483d8553099a151aac7d1050f8a1eacac794231f26541c8cb51a99c8a4582a16d4750e2e187c8c8884f2859541e3d59507235243b483c8f2b0f5244dc6d691530f7a3fac7d591e30f7615342768e5109c2137429785311cb61bf483991c922d64bec8fa8f090666432a839c7ab086246427f5c7ab2352541c89b91530f7a36b479594cb1fd65374a6d8f6520e6526a7b2c7ab1eca18a48bc4feba2a61ef46d687a90f56541c8d48feb1fba526c7bd94cf24064fac7b287bb043247d4a9281c527fd526e3d58db328ea536c900c61f28a944de83c91dd20f615342768e3b1efa3944a3a861f226e50b2a83c7ab29ee563a67fc6db0da21b1c3dd8e4523ce45863af884f0ec146a68d487ab29ee563aa0dc84f283546a668585790af61eac77893131b5a454c3d487bd23ae509c10c82891c8a3e043dd81d50c620ee436d91a922c233fca8354bd89be52f4a6d50ed8f5e43b43d5958f026a463a8ebd1d7109e36aa9a4cd3d233646d2ac7c7b50f32563a8ebcd3d23ad32ce7ba90c7196544163d5910526925154862841524023dbc3c2870f1d1e526c37f87bb1fba42448da87af1c8a36aa9a4d10526921e146e884db09aa530a900d1050f561e143879201299e45ac86293eb0dfe3a3a900d10524021e149a493592a4e4772900c7ab0f0a48ec9008dbf0f5e39149c05201a20a1eaca2a841524021eec91d92610f524b8c6d987850e761da49fb932f28623eaa900c7850e764802882d1050f554806a3a8ef11eea480472287aea20b44143c2861f0c52424431887bb23ea1cec9649539231144163c2861f0c52424431887bb23ea1cec7b792c9236a54e63d78e450ec14c4e9339313293e4242714c3611c51386e70d95392209485639f8768a2633b7c89887c4a41348243e24deb9bd61eaa793d1c925f63c9a94fcf21253d4096a319024a0eb41d491753ef898e4fbc90a8f2ea6734ce43d85109a212384a6f8c4af1be144168828e2ca42b47d412e92150f7539168a987bd1c8a0c2c8464f298f76071401a821504ba3ca28f9c7af23e64d4c3d487c3229e1e6476187ab010e518494251f38f861e643e191f30f66445c6b68ebd27824e6c3e28d1d0f61445e88b87af23e61ecc76187ab1e561ea404387c326ee1eec36d9519250a493c9b68e7328da13b48ee91530f7a086479a82bcaa334fdc76187ab0f5e445c8f987b325ba1ebc79587a91d861eac9bb87bb20f21f0c8f19519263a13b49688d530dfa35a28f9cec30f561ebc88b8f2b0f52021c3e191f329964afc9bb92851e5e1eec968931d0f86393c90685311e22377a942cec3250a1eaa8f9cec30f56021c3e1815d27ee47cc89c8efb1cfa1ef49278219057947ce8f98fb902cd445e3d791170f621f0c76187ab23e63b94ac28f2b0f5156168f9920d1d861eacac287c50f863a849768033010e42540ae93f72ade3bec3ae87170f7a34f46b28d771b79445e3d792ed1d861eac3e18f2b0f52021c71f91171bbe3af4968924f0a6a4fdc0b08fbb0f8a530463887bca22f3c447618f2b0f5238fc3d587c32a46493a716ce2d222d3b967908d6d2a463b92949d2e72525371680b8dc4a3e747cc6ef8f11241947ce90687c323e656442ba85672146392aac8d20d1d861eac3e191f3229e4fdc78895911bbe3a9c3d98f970f8a376ca798163028a32ac142943ea41b165c9068e249f2f4fdc2b385750f8a428c7cb8ec30f561f0c8f991431bc20dfc77382b123f13b9e76187ab0f863b9c8578ed7299640da8a1c2231d861eac97d8819056e09e414291431eaa1ea410f8e770f75392e72587c51d861eac6ed94f32332493c15e51999d861eac142914323320aaca57944a9c971f147cb8ec30f561f0c10f87bb26da3dac72593e520fe0ab4158829f064642bc8cc837f0696450a8f9cd6d23e648342cb4d01a26a1ef2ac2c7c31d4e3c44ac24d039a06) (ReplayFast.packedGroup 6 0x4e1c73984dc9ef31f0c7d58e450f753dd691987b4aa6736cc3f09532a6d747cc99f53738f2a35829a4c7851ac13a268f987af22a6342c6878e89269236cc9b987b31de21ed43d987431ee253dc3e290a70f861e149b58768a6931ebc8a993491ee93e3e01a8f8f1ef151fe3808d609a53466c6944f598f8a067c7ac5373a3e64cf2a0ed2cf09c53dd68f9933d0f65533e4e7957aa4b3275c4ec89cf24b25542694d1531a16343c7448d071a523dbc8da5483a906463a893c6290c3e39fc84891269cdf532c3d591531cde533c6d990c71eea50746858717240213349b953658f760c2c9b254cfa99e4712691d1f323254f763d984ed0e824f729efd1532ac64622737c415081a47148638d28aae71e1ca484e5f8f86453c8f58e5f2ae5386e76184e29b8f275c4fb54058f7650146e35573aae61ebc25687b30f861b1c3689210aae71f0c8f987af095a1ecc8b392c92ae61f1470d8e6f0f62067c8f54e6f8a0e39bc9ef85250f52348ca3f914b28a61eec8cb94991ce955ce3c295729c371ebc2568e8123221f1470d87b1033e47aa70dc7170a0e149470d8ecca2cf459c78587aea2cf47d48b387c30e023a043e291f31e2e1eca785cf0b0a0e1ec43e191f522ce1c049378e810f8a067c8f54f0ba3ea459c3e1870124de12b48c88f6b1d021f14785852525c6348c94787ab04ba1eec70d8d651c2e1ec40cf939f1d5a4ba270dd49923d5419e8338e1aa4df47cc3da51678f5e12b483d87c30d8e1b6c3dd84ad04ba1eac971916724de1b446b4914f0a4a40d487692cf04ae09446d6915325ce39143de87a91df6071472f878529ba1f148f184ed21d64eb49f994ff2a3949be87687c30db61eec12e87ab25c612b48a791f30a4a142499e87b0a1db1f0c25690eca2cf47cc3da50ed8da21b1c90887b2a24f4bec8da4d619df61ebaa7ecefb0f5d37d669991c8a217442c6fa94fd15fd3d460cf91ea999342447be53d79cb60ee426f54c7a98e43243d45533a1723df277dcefb0f85422e845953327ae1ec29b0cdb3210e41eaa3dd47b26c13d2e26a8d489df73bec3de875d0eca3cac97d8d3d0f523d2c80b86d10db61b1c6298f2923ce559c3d587b319923d4426a8e7f1ac13d2e7a5875d1df61ef410c92fb224e0af2629cc5323b934a68a9941c9ac33e448bc92010f62416c9fb8e8e9c531f140cd8e289f231eac8bc8f911a4a51d283bd0771eff1b6c3dd825d0db61eec7bf81350f5e4b3c6b093699ce600d49b484e2a4bb1ebc8a990f89ac3405c36387af1e561ea46e287bd288e3e84ab191531ac238ea6e2c6db1b893dfe8f987b4a027404c2714e9f937226dc74f8f7e98bf454c62f91889d731b1c3e14cc98f8635266a4907a9b5f4af485e81991b5d352636b86db0f76352476190171b5a4b9c8a987a90f7a085c0e28cc90f564eb475c8c8124ba4f3c7218d291e123c4c07c827d09c6518c876525d8db61eec3d487bd038a405c9d6925d23ea1eac6d686c70da2459c69e949f2ace48eca84926f0f61459e36d87bb0f521ef40e28217202e4eb4640916728c635fc36386d10eba3a848b091e327ee1c0438d8d5f220a561c72851678db61eec3d487bd038a4eb436386d122ce03ec271875d1d4245849aa93f70e021c6c6af91051ca233e467b91b71a6610a421291c89a5347446948344a75b00f401c84e299931b6c97387a922a61ef480b8f28a70f4b9c3d491530f7a36b436d87bb010e4e1c08281c50dae085c80b8e43068a474466493ac9a9347cc3da4ec3a59e1f0a882d09d24221ea482d87b2a56f1ea407c92b6a05b1cfc69e875e9e473c8c8165013a59e1f0a984cd6328c64c2299cd019267135866b09012a59f4b3c3d591051d861ec43688d49099e484499e87b2a4df484493787b31eee4c9c7e9905aa59f1b6c26790170f76097483d9447259e4b9c3de8dc70f5154c63d58e952a614eb636d87bb25ce1ea48a987bd038a00d49e293ad1d7544163688e5b0f5613448828d1f1abe458497d90c51cfe515268fc4cf23c5441636d87bb099e391483d5373a6e621148db5373a6e6151a876cdad22a6536c3de52a9a5521eec87691050f8a1eac31883b928aa347ca7c541b8db6506c62c54f99d861b6c1dc84df0a5253e2761c7991d8553e629790c50c623c5c85394751fba1bfc8a085a11cb653e43d74fc18a5a14cc85352a9a1da44143e287ab25524c4c7e087af2b1e4c043ca86d720f63c5c26e9567266a391421a8de70eb94c066008be526263f0455f89270f5640746f78cc726024cec6b58dff2a8e27dca958e1514b24064aa890ed139e442452a9113255239bc5238a4f222a44346c8905f2222361c3d7947913fe55ec88791471602442c9a38e95220a54f488287c50f5639749898e9524423edc10f8fe71f822afc493901d1bde331c980933b1ad637fcaa389f72a56385452c90192aa243b44e7910914aa444c9548e6f148e293c88a910d1b22417c8888d870f5e51e44ff957b221e451c580910b1dbe2e9c8198fab288e549458487bd29023b848908df720f636b4ab38e4519fe423460884dd061236d4a6d80f9253154f64ff89cf267635ac3d794791bde331cabd87c51dbe2e9c55f94470f7a50f41448c1128a25494a408ee11b3e44845438df7267a2bf4a9e8a5f1df154963d792e720f5397695487af0f524b9c83d4e6f8a0e)) (q (ReplayFast.packedGroup 6 0x4b749fb87851ed949969328c74a933526463a5077a0ee31d2683cd0718e93d467a88c74a3e747cc7c54e299c5231d299ed1f326793d667ac8c74a31b47cc8c64de1a3e64cf272fce5f18e942f685e8c749b5f36bc63a5209980248228cbd1f3232d3d2663a91f31e9142de85b8c74a3d747ac63a50a9a15231d297ad2f518e93cce8f58c749b3f47ac63a50dfa1be367a9b7d0df26dd3c4e7898c74a663437c9984f17a3e63c5a960d1f3258152fe86f94bea253437c8945559a1be556299fd1f3267d514660094509bef437c6fb4d45a1be3512948d29118e950cea198c74a9c347cca705593a3e6564aa7bd4f718e9513ea278c74a28f47cc78b4e93a3e63a4a8acd15918e94af695e8c749ddf47cc8c65305a60a31d26c8d1f31d2543d68f992c0a27f44fc63a5295a1be4a526dacc011b69446e86f911aa16742cc63a5049a3e64122796cf2d18e9489e8f98f8a9e333c6463a4eeb9dd631d28f7d1f31d25463e0cd8c74a42704e463a4e27826631d2a63c19918e94bae0cf8c74a32747cc8c95007a3e64632852c13518e9524e142834b29253ae630f8717238141462508e3b1ca21c548c84cc7a3e64cf270dce1b09b93fde63a90df139e2f940998d9313fe3fda6c3d3f72322214486d541da83a13727f9c70f1d1d3d9630f871723213fbe7f787c4aa371c3c8e04d2f8e1e47027f7cfef1a5d517ea2f87ae9c9b47cc7264f9b9f361eaa65dccbb2a354da60219368aa07540c3d7528ba6d64a2a900d2011ec94ebe18493aea34334f48d053c5a5ce4f128b2c3b722c93fe6ab18ff8a1e743cc6008ff2a223437c8888d86a20f437c8838d869def437c77b8d869bdf37bc6634de99bd2331a736d0df1cd954de86f95369dff1ea403b8efe9e833d0482887ae9e83558c8b087c2a0a347cc63a91532ac64634a2392bd096241443b4956d1e823ae43e190a5200e4dc2828c7850f853d068f98c751e561ea4258918d29c247749fb8757210e3d0404a868529520afc10f90510f76456493b84de9b43437c88d8da1224a422c897901525d54d9636d93649877437c61d551b9aca39d430f87bb2a361eaa85cd46b219242e4a634f7182da31d48f987b102761ecc8c68f710f8a1e3495e915b0e764a8c37f878d18ea3c8471352f98f8a1e3497c53eb8dfe4faa79fc7bd05123cfa664d4751991459e0a2807d02cd33a67da8fb7028a33a2a0ccc751cbe291a9a0d34128d6506292ccdff24b1437e8f98abe98eb47cc3da50c5a6d64ccc83187aa99671bfc9a454fd9eea1ea2932c1351e421e5c93294fca8ff1e14a3f4cd999b24faa6e3ce071be6295c74d911314c2294c80c8eed1382371a850d0a122814a8e3d992a31d9d338e6b28ce322d552463d7915318be47742ac9490a9334af40cf9499196554263d5916b2a1243146fa91609f43558c7d0944722c215647e78f6f27bd4f763d9874127ba501c8b04d9ba93e1c242d09140a4671eac91994291ef54a9676f91f51dba4a949fb8d9b18ea381486f89cf22ce47cc1a487b5157e1f0c600933f1e921ec452f9019242641b48c7813913fe37cc52b8e9b2222361c8f791eb244e1ecc543933b28f2497487a8de913ea1ef459a8d91198e3bb414482190616442c4e08a5313ae3b8c7d88eef1bee451c8188afd268e2cb487b911f1e664aa45d38de11bb60b0412e8f7f05460e2c1c687bb160e436c7df8ded20661e543d48fff17ca0d149a7955120d644bc892911b1b122ca46dd912b20c2365488e917525b2440465a8d66a31f47cc8c750dfa3e6564a952d1f3254a47bc3d952a5a3e61ed4ac987c3267e1ec472f918f28564a9486f87ab04b2094c7bf944f27c639cc75490af1f594f8e13c93e2a8571ec496e92a8a1bf3eac3dd825d255148ce3d58fab28623deaa57d1a707361e14a574d07a17a47aa97ccd0b1a0a34343e2873b2555466e39d9344a38b34a4a3a91c4a5ab47cc7494f75a5ce5062744d3f7237d47168a991c4a35f35a474291ae9f1f3e3c3d5536ba6d647cc3da4f799ef21f129b5ce5f26d554ce3d795331d114dae8f9936b1eea1eca809cd3d0f0a1ce43b04f43895e3d0c1d690129ef31c2c3798fcca6d71f0c9b591d69d13058c0b28db30fc242e48da536ba6d61f143e18e890f7a35fc7bc92d523364be47549134a3373a243de87c326d61f147bc82890f5634f48cd55338f5e058c0b294cb2a66559c83d519b8e921ebc8cd8d071a1648cc9f5918921be50aca148c971ab246cc94e929b299619cc67584e709ca13b472890c109b948ce8f987b50f5e53dc7b7923324724a6c8da92df02c64b9c3f087a8a1bf1d243d7919b1d121ef46838d0b27d63ce48c4942b2852325c3d48dad1ab24a7494d94cb09ce1394276857f1ca213747d590c10f76170c10a90dea5ab1d243d7919b1a0e342c68792d51cc21e348d990270f563a5431694772ad23bcc34d87a9285650a46ac8ffb19fa42ec94e929b09ca15fc6c65027a5aa47cc3da87490f5e466c813816325364af48f550279afe341c04390b9204d3de63d7936b0f8a1d248cd91f30f6a3de491994f723a613b42738e890f7a1f0c72893f70f8a3a04861869322693de66838d0b1ef234f49f54f79a3363de4a1287a91a7a3ce27bcd1f30f6a4dac3e2874923364a6c95e91eaa84b509483d8db302ce03eca1287af0f8635fc7bc87ab1f5e) (ReplayFast.packedGroup 6 0x40c48928b2d223636245948e1d20ce440494a932529025414903ce1f25fa1ef45999207241152e6a5c91c0a2534fc46b086fd203240744e78927182227fca0d91292382546c38a8cf728a144a69f887af283627fc6b086fd0dfe406480e89cf124e30443638f4b24be51548948fdd2026514268acf770ebd393672687c2a7cf3a54790954f28ea4f9a726ce4d0f6647d49f887af1a2a1f149a48cb30f0a1cec37e958b1a9247046c28f6b29c61c2c848915b1d0a338ca8d91d3015e4af47a94ce38f8a4fc43c291c10e1632cc9a486fd29c636143d992a90f624dac6718d6525ae14746c74ce3a7e24d2437e8785196647046c294e328ea338aac5d3f10f8a4d243d984a12b164bec790949525524b5ca3f87b0ab174d2437e878520d2363c728870b238151fe3c2947f1e96562aa3fd36b27e21e14659934928fe47046c2947522d53456726825d0f664aa43d892eb200d3a666b086ff20d246d474c8e3aa2d7532c8b58d151a4a13dc8ea4e4d9e56397c7264cf7a4be44a2726ce4d0f513a863d893f11d423e2467b8ec3238139361288e4d04ae4c22726d05b1d5e35fc3e193fb8f624fc48a390070f8a4af465993faa7e34fc43e152cf9d2a0af270dc3b91c361eba9f8d3f10f664b3c72f8e4d27ee1ebc7b687bd05120dfc799818724a5529ea8d87c4a5631ec49b5813b1aca4ac4a534e4da7e21ecc72682890f7a3db43d74e4da7e21ecc72687bd1eda1eba726ce7f043239349f887b3259e4dd48c88e8f202e1b6c36b87850eb21d441a287bb0f5e1f148d4918f06c2500c18a92a523ba0d2c1a48dd71e454dd69f887b3217a3cca726d3f10f66393474a862d26ea405c36d86c70f5e3db47a187bd0f523ca43cb8e8f1e4235247a58e3b242a3e42741d0ef21bd4fc63e193f10f7618c41dc8e830db63a4ca2a8e5f24664d5c96394f72906564c803944f09be1ebca658cd1096237f496f942b267e1f1439d9371237a355485b93e91a06458a749ce9325fe513a9f8d3f11d064b3c85487a9020a3ea2854c7af27e24b3c85482ed26f642947a153f1a7e21ea43d795931e8542a672f90a8a7e34fc472f90a9a59e3a0c3e186d721521ebc72287af20f647742768e3b096241e49b08f7d2a66463496150a98f2a42a28c6c4ed231a3f3c975922ea7e3397c3e18e83259e4fc4a49821f1a521ef48ab82891f7a327ca4a92a90f62372c9dc4d298f5e39143e18e8324ba1b1c69490bf28ea401c893916725d61f1438587852381459ea159166a17f1b1c30f87132382213c8c853f18f864fc4a6590bf0da21b1caa450bf8f5e3a5485f8c5f1af245948e29153230e4fc407d80f929961f0c31692cf26f2513c8f190f909c20eac21284e50e263554a6653799a464de495e8ed325f142fe8c390c727e203e4a658e950f861ebc74192cf0f7a085c85f8f3f1b5a46248488ccd068a3c047698d491b0a1f12666c7bd042e0ba46b38ccd05123ef2666c203199a0dfa79fd2cf1e7d461e3d78e45230d4fc69f890bf19d94fc67418c9699db1ebc7228ceca1534bec3ad90a91eb54ee6a3193b91ac5461e74a90bf230d3a0e3e18e830f8a4fc431886db1b0d4fc63d787c30f7639149f886c725414fc674187c527ee1f0c9f887b10f0a4bda9f8ce830f8a1ebc3e193f126d64edc6c3861f28ea457c3de9153224d4ede9b587bb0f5e4b3c80b8ec30dae1b443638e8524ba1ef410b8f131e861ea40e293b71c36532c640902504fa3c246d691dc99031eec6be8c8128ea4da4a9882891b954ede3d784d51c8a462a741d33f1d054dd631687971eb53a0e3d792a50f623a0c9fb87af0f8618b496783492b263d0c3d493750f2e3d6a9bace950f5e405c76186d70da21b6c36387bb24ba1ef49d582171b8a07142719375068a4edc250831b1de61d346d691af0b8a4742741c7b127ee1f0c954837b23de3dfc7419135232249d43de4dfd9eda06246fe4f7d8f5e47749b08f7ca59f4b3c3d78f4d0f620de4a1391dd20f613b472f94cb1c7605946c1813d28ad3d367a6830b0f7954ce8ad85532a653df6a7b854d1ef93d363d783791e9a390ca6584ad1cdd390e72187ae9e9b4b3c3d7915323ba13b41bc8e431e9a38ea737c16502da401a7a6d2dd29963d343e18e6f29ee4b0a6c2c61f0e1a4702967d2cf0f6549d692e8715267e1ec2967c30b0f7a3db43d74c3b963e30ea7b6d2d50f8538a60a180f902c94b5696a9446998f449488d5167a2a641ea96ad4cb1cbe393496a87ab1e861ea48b384a1198e1ec48a98e291eda405c36d92cf24ea394426a87bb1b0a524c9e78cf527ee468474793a1237253dc8bc92011b6635fc9a88d631ace09447b953a1a2b653749d051a18f621eac39391a129ee52aa8d0d1a1240133d672f87ab0f62325c96f8cf5236e53dc20a8e8a9c53397c7b5870f1c521f146748fb7069605727b6cf6d203e213c8e0501fa996397c7b693f71c9a4b543d58f430f52325c61f8cc7203e53dc7cd501f8c3e454c822901f1d153db67268cc70f624b543d594cb1cbe3d0c3d491671eda46447b286310f76524c9e78f8322b653749d04f839c9a331c3d892d50f5612c431887bb1f0647d47a187a9294a53dca1093b3236e36cca3a8e5b26a235fc6c28d671ac60ba47b95421885a14bc26f54a58c52454c82294a5084e508296ad2d51e2e341c3e28f7f288e))) (q (q (ReplayFast.packedGroup 6 0x97415e803518f2488a789d3f10f8639349fb93490f8a35843af902f22a61ef47899337231227fca3c91d726763ddc933892729ba4c4c3d88a6125d63a7c69182f1139e4fc472693f70f864d243e292eb1ac21e5c76f9419174e3044a28832b1c4e484c8d3829b05460a948318ded228e2a1c86f4e9fa7e239349fb87c326921f149758dad13fe51e48eb933b043e348c74f908d068a4bf495b8ed29d3f42944e792131c4e4fc472693f70f864d243e292eb1ac21e5c76f9419174e3044a2883051d3e0c9471791a71ed60a6c152919120c618c45848d44a66f1b4436391e69e274fc472693f71ac240bc3e191530f7a1d7c8c48dad0e82475c93387a926921f146c08ca9020a4234789907923ce09dc728933725fa518c73594db278a3774a5e92011892132c7655337a7e239349fb8d610f861e5c10f93491fd21f12817d3f11c9a4fdc3e193490f8a3c5c3d951539ac2558c8a9875f231346248ee4e4d9c9a1f0a6ebc2151bad39363d78e4d1d5e40bc314861f27e24cdc8b08e7f232e4af49489305227e51d46b287b129a21ecc85e918f25021f1472d86fd26915346314861f29a210dc954502fa14a3abc9f8862d0c3e18a48178f6f086a393499b944f0e4a4f243d4941d2996433426f884f043e0afc96786fd1cbe1d849728c910f7a454c7d08c530f66131c82d4c9199220a0ca1e87c50e76363c39b87b3098e456495852e59aee35948eb92e4a89f35849a487270f8a4294a2795030f7a50f46bb902d1ac9540ea8191470f6540be75786290c3e18b49f890a5205e35849a487270f8a36a4a8a87bd1bea35946bb943c9beb34f46fa875e9b534fc42189475289e40b69b5902d1b521ec282dd05b0f6140be7578e4d214a1c949e487a9109e1c7437e8e5f0c52187c3168ba713fe40bc85595150f7a2cd49d7933727e24eac6b29419251237a44e78e07267227044eb89f71dda294c6e38e051be6295c88887a91822553c3b091c90f662a2466f8ce519ce416ca2f8e6d236e43bc822927b0f62297c8858e5b1ffe3f84a288ee31aba533c61d53ab9a7a37d43b050ab8e4a4fc4427861f086251d4855936b1a7a1ec43b0873f1b5140be75793f11c9a18c4852872527921ea4427821f0c3e40bc19c83370f7a4eaca028f29038a532c64b8f271a22315c838502faac640bc8a993df1a663462757ceaf26c2404c3d993f10f5e393495091c1043e3bc482792fb1d3241ea950c6c72541404e72f91470f8a4fc46b090132ada494c09d93faa6c33abc3d787850f2a1f149b08f1725e53abe3d78e5f1c9a4fc497391530f521ef475781c5042a35f43cb8785109e1e543e293af1c524bcca4c8d9e9c531f1472f8e29231e494c0a2901b25fa4bec68a95109afb1ebc8a987bd042a397c97387a91d5e39349f88d610dfe35f482d87b11b8a559ca848e95259e53dc8a3900727f60afc14187c5217a4a44a5655679c9a1ebc97387a922a61ef46be8e5f20b61ec46e293f11ac2559c6d78a8914be50a4a18901d283646b4a5c9405217a0ce48c94dc59e2e3714a535509a7e2358437f9508aacf1bfcab3923b238e54226d7ce5f27e2358437e8eaf20d236bc8034d7da7e2358437e86ff0f5e397c97387a91d5e1ecc6be90911e9241a470f94f7200e429c9598ecf227e4b0a70fc7b327e24fac8eb94749e93393499b4d7d8f661ebc8a987bd042a4b9c3d481c51cbe3abc6d68e4d1a1635f47a492fb1e42559c8e382c51c3e45bc7508c9927713d263d793f120d2358437e8f490e263a1471d91e29e934fc46b086fd0f5e47043638e851c76478a827d04f05793bc67b793f11ac21bf43d78ef128ea1c4c74291dca3131d3c2ac9188a5e74fc43c287c50f5e1e5c10f87b31c9a4bcc3d892a9057a4cdc7a482bf1fd2458464890af1ff21ef4a8f92e70f5251bc9a5551faa3e46d27fcc7af22a6547c7fc546f806a51bc0e28283012e488c02b80511b454bce9f887850f8a1ebc3cb821f0f66393497982bd057e3fa484e8fa119221ea43de90af0506504a979d3f118221e148198db50f8a3b7ca288797174e087c5f287b3267637a43d79479150e397c4ff94191c9a249c9548f2b29ba298497987a926ba273c70389f51dda294c771953725324b3c9128f49057e484c64882a5054643146f690dea5332a1c70287b328f2369452b91072552298474d8e6d2216249c5d3933b1bd23deca8a8b090f7a4ebc6eb9299218a37dc6b592591f6140763d793f128362c2480e892713fe087ca0c8e4d1822358437f86fd1bde3dbc74a92cf057e2e9c8988fdd28aa0eb47a591c11d72546c85e871525121f14819904924be3b7c76e82a51b6a484c7fb5131a7e2358437f87af2832343c898912905061ef4a5a8d331ff137be9f88d610dfa273ca0c8927203a37bc6e38e6d203241b44e089d713ee3fd45298ee32a6e4d1c7028ef72216506c5848e4d18224f6c7c486c71e96497c90090151ad65544abd906b272644bc6fb91252062446c6c490130f8a2cb45948e1d283240546b5955120d644bc892911b1afe1ea487b945120ce440494a93252902481c6b14f89a7b61ea49f88d610dfa1bfca0c8e051dee249c80e8def1b8e39b4885901920da27044eb89f71fea294c7719537268e43dc7268c1123823ae4a8d8f89217a1c5494487c528a2497c6b5957b2aa24e4c8358df7225e) (ReplayFast.packedGroup 6 0x1eec12e821f201a0afc9b7940b1f6941463d787c30f62414436d93d523221c5490850c78e821f0c7f787af0dfe527c72690c723121eec7068d9b22824f346d692e70f7a386ca3d87a91b7a3b04a9f803320f939463e186ff293e4dcc7f787af0ebe1d04a3c89ff182232cc8198db51dbe4cec6f48e5f148e47cc8529079213a273c72887a9010e3dec3dd93d523ce4cc453093d727dd3dee7269376a5531f0c37f949f1fde34043d592a91c9a431c3d887bb1ef61b6c1dc9225232242943d7875f0e8251b2680c7b32693451c7f74de19e2e3fbe3e187c51fde37849a4873b1a021eca6f0cf7f0f8637843e2878d21f24bdc3d88f6d267a1eca7b6cfef0e761f1287cc7551fdd3a0e66d89cf1d0537867f787c51bc21cec3d95401a80238f426390f89bc31f147bf87af0f8637848fa8d011eda4d22680cf7f1bc234047f787c30e461d549604d019a023fbc7bb87c50f864fc430f84370c5210cc21c93492a46137c3c287370ea61bf472d915923924a2c3d84d019fde1f143e187ab0e761ecc7bf8de10c6239343dd4fef8f8a1f0c3d78fef28f21ecc680878d13ce27a427884e91ca237848598f329fdf1f0c3d78fef0f8a3dfc67191350f7a1e14ab194470ed24fdc96e51358f8a1f0c3c287c30f5e3fbc6718e5f0f661f1489a934927ee1bf48968e851b221c3c3d894cb23c5364689a87c30f8a4d2437e8fef0f661ebc8968e8527ee338c72f8d911b161ec4a6592109b2344d43e187c5196636443d78fef19c60864a4692fb22c144b68969135182236d43e187c5196636443d78fef19c61ecc385905f0f6241946c592d11e8144d66c887af1fde086472f87b30f8a0c2c144913523ea34bc3d88d4b24ba372c3d492e7095e3b226e5cdcb27e244f48128e311f5d352e6c887c30f5e3fbc671913523ea3ccc95e828904321f143858d4b237e1bfca464ce38f56338c695ce4d1a55417e7f78a8713fe369482f8d912832295c88387b3267637a49c7958313ea3bb452991131cda442c4e087c51a6a34ec79887c30e162e9c3d793ed214a273c4eb89f1278e293c88a953729522e6c7bc8fcd1b162f946a68a611b262bc47d894bf15f637dc494917d1c9a2c1ca9d54a98f861f146598d910432523414194a925a239a29f6c7c30f8a32cc3858d391a76364410c8fef0f66465c9f68f2d286641d437c948d06824bec85854cb8f5e532c2578e3b0f5241a48ee8087280e49fa6c8c7c50f861e346c88d0d1a0a342c95592bd1ddd36467f78d910f8a1f0c3c68cd90f623dfc6974cd99fde33643e187b30f8a4dac6b28e610e0a55aa730cfef1b2233643e187af1cc241dc8a787b31d0a4fc43d5936b1aca3dd43d48eef24ba4af47b887bd237a474c6f88219061630fc8c58dad1b9a4284a3d95011f01453e9f887ab0f5e1ecc7ba87a9010e1f143e1878d0d8e1c2c697914f1d121ec40b18f711ddd41de83b8f2b0f5141de3e18fef19b23a543d587c50f1a364483b914f1dde34bc3d88f710f66021c0b193f72ad539863e2878d0f6632cc9a486fd1aca39849b5908f2589336666c946b1fde1ecc6848d0f0f5e4d043d487c50f861e34a7b92a3187e1da266ccfef1a12343c3e18f2119b24af47994d918f5e1ecca7ec7c30c5a18ac3dd86170d264ddca7e4fef9fde3402859c681216534067bf8de123ea1ebc3e18f6d259245827b6cf6d1a013dfe3e186db0f7639343d58f7f1b2137863e287c31bc21ec43c28d2e9fdf3fbc96a4d2f9a5e1f0a96ac7c30f8a1ebc96a878d1fe64d949fb94c71d5e546a96ad2d52ae53abe3e186db0f763abc3d553658f8a55cc3e187c5298e1c3c3c691c10f7a3dfc9b254c78f62531c7774ff38f8a1f0c3c68ff30f62531c8f54ff39fe61f0a7f7cfef298e3bba7f7c7c30c5a1eac31587bb1fde1ea404380351bd53fbe3e18fef257a3bba7f7c6230c2e1f143d8870f0f1a3fbc79c8e86a7d73c849f54f398cfe19e479c514fa29e3d6a66cc7b30f8a1e349558d0d19b14f5636984b127a93d067a08d1b241e399c3de4e1b9c9a1eec3d793d70d9238ec70d4cf38f661ebc7428cf31fc54d069739340a0cb1ecc8328515230146268c48f6f2a3d39369f88e4d27ee499c9b987c2a4cf1ebc9f88e4d27ee1f0c9a487c51ac21e5c76f821f283230445d3945124ce3fa4795945d1d8a50f497d8d3d293e52547f3908b124e52044ff91470f662a1ca3c918ea87b4fc472693f70f864d243e28d610f2e087c7f48ec5228e4fc472693f70ebe3cac3d492671ede35843e193490f8a1e5c76f821f28322e9c60894510f662a1c8eb947913fe3fe4a8f87bd1b5a50f4a3481c52902418c63c8927231f4aa486f87b1139e429491252679c9a4fdc3e192670f664fc49a487c5231e367a933ce4d27ee1f0c9338d3d293e332497393129993477427684e71ca2332430f91910e2638ec83d5313a7e2499cab187bd0f52071472693f71ac21f0c3cb92fb292a4c4c69e949f0f624d243e292eb043e319ca6e8dad24764234661916f1952375c6b18c6b2879375e9f895630f7a39349fb8d610f864d243e287970536375c64f94af064a47ba6b1d2eb1ac635dc95b813f1976359c1aa91fe98cf319c6368c6f2a85499e9f88e4d27ee35843e18797043e4d243e292670ebe1ea47bb902f2312454c6d687bd038a31e49898f130f620d5c7ac4c798f52)) (q (ReplayFast.packedGroup 5 0x41a471d8e8523c55676ace8f6b0f6156768c887c326921e5c6b086fd1e42340438a90792b393dae7b58f2b0f513dae7f792eb23223dac7268e950f864d243cb8d610dfa4fdc6808e5f010e4d748cd93451eee41e478a8e2ea32339348c887c29e2b3fbc78a9149065a0c9c76993b10f753e3e7c78b069c9b1f0c9a487970db61eec72690f49d2b1f0c9a487970f563a548e086db1c9a1eea74ad3490f56340474a87c30f2e36ac3d58f91077239343dd53499a023fbc3e193491af634dc3d58e4d0f761b6c1dc945523223dac69290911f823f7465292250f623bac97581191ea63eac26f87af0962132c74291e725393f069b58fc10f6148963d58fef1c9a1eec1dc94551fba3e4491287b0a323470442791909a6f1ebc3e18d371c9a1eec36d8f6523823dac6bd8d010f863fbc72687bb0db636ac7d087bd1b7a35dc6b28eb9273d3d963e18fef1a6e39343dd86db1af6340442791911ed61ebc8eb8fa10f7a36f46bb8d651eca4e7e3d892eb273d34de6bd87c31fde34049a48a871dbe2e9c99d8de91cbe291c7028c1112524ddc3dd8b071a6e4dcc3d789ff28f2369452b91071dba1e14819945123ae36d48458d6b1bfe3adc9c78cb72b0655446cc89f513b23bb4529911322e639b4a9b934721ee49c46fb91231f62533c52f90a523e53ade7f7909d0f5e51e44ff8edf174e4cec72f8a471c763adc90887bd1b0236f410c948121be273c8528c411d823bfc82a4edd8f863fbc6809349150e397c5238e0526e61ebca3c89ff1b4a295c883933b1bd234dc6b086fd2652560c4fa8eed14a6444c736910b1dba2f949bb87bb0db62c1c4948d7b1dbe2e9c6089523139e41bca9b934721ee36ac83c908b1ad235ac65b9551299e2bec8359123162244bc6fb8b2d24e22bdca9d90f3161a51446ca8b291a5e38748ba8a61198e4402a91c7c30dfa3fbca9190a5244e465c3d892bd23821c5467953739a6e1f0c9bb87bb0db63fbc6808e5f0f2a4dcc9fb86fd213a41e43d48d69010e401c620803302c245ec6258dbd0f7a3c742f28fa309ae3da2803c7c326ee1eec69b93730f5e1bf484e87a9010e4fdc3ca9007210e456498e4d379af634049a4926b1a731f0c9b993f70f2a1d0469c8d371cbe1ebc7429211281e532c9ee87b0a4d734dc69c926b0e8224a454387c31fde3b7c5d3933b1cbe291c60887af13fe3a148ee916123ae4a9c973940727ba4bec84587bd23a63afc6de91f7257a4e7ca4089cf0712437ca285377a6ee3cac3d44d7b8f863fbc6809349150e3b7c5d38e5f148e30446bd8cb3293e1bfc6b0937328a24aa43d789ff0ebe51e43a08e510f62297c863892920a2) (q (ReplayFast.packedGroup 4 0x3fbc3e18f331efe3d4478b87b10f6647d4a7087af254a38f4a0084c724ba1ef414490e7070a455c3cb90daa3eb3fbc78b87b323ea53f43d751f5a3ea50067028fef27e21eac3d78f170f663d443d88f7f29c25002702ce050f8634ac49487ab1fde43248a387b326762a1c76f8ba71c0a47d472f8a4718221f0c3d789ff28f235843c2884f0f2a51448eb92c90ebe4ddc3dd861b0c4e49dc73a908b1aee36f43de93f9256a3fe471f8e829ac3358485291ee9ac31f0c6b086fd21923fbc8a38e051a2634e499487250f661ebca3c89ff12521eac99d8edf174e47d472f8a471822273c71e8e5b1b925564aad9079213a36f46b487a90f7a353c8a595630f7636fc7d194509a731eac3d98d3924d5432670287c30f2e43243d48d010f664a7c3d78dab217134068a38fee9c0b397c5238e0518223fbc3e18d01267637a49a487971e42358437e86ff1d2a4644ace8e3b0f6229849b593330f5e27fc6f0947920d23694543932914ae441cac189c11d3627d47368eed2216294c7719537268e43dc97592f524ca52446908775139e1ef459a90911aca4a4c9f5945113ae4f9c3d48cdb1f6224a48778df71b424a548188d89165a4824594911f25723e3c83352eba6923fbc71d87b125d63c6271dc7c326921e5c6b08d0123221c5437e8f210f5e) (ReplayFast.packedGroup 0 0xe0527e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000000000110102000000000101020002000000001120100100000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000000000110102000000000101020002000000001120100100000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000000000110102000000000101020002000000001120100100000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [32, 44, 53, 56, 60, 97, 113, 120, 128, 169, 176, 184, 188, 236, 253] 0x2000100000000000110102000000000101020002000000001120100100000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
