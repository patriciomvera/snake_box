import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a224447889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14e29451883) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e434859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14227c1081f)) (.fork (leaf 0x1101b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e27c4781f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10f1dd)) (.fork (leaf 0x13623c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x109151) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc59897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x103145) (leaf 0x5)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1942a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x10e18d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f636c5d89b)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb5563234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12e25449883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436851) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1111c5)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10d1ef)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x18620c21803)) (.fork (leaf 0x1622b45588d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c48851)) (.fork (leaf 0xe618c29833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x101147) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce39471863)) (.fork (leaf 0x19e27c4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16228448889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xea19431845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x101153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc53897) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba15426845)) (.fork (leaf 0x1722d459835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844f821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1101b9)) (.fork (leaf 0x1021842e859) (leaf 0x11b806))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f470881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x19222424809)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be35c4f897)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x73066)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b234464889)) (.fork (leaf 0xde1b435863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd219c32863)) (.fork (leaf 0x16a2944a835) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844e821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x11218f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be36c678cb)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394718c5)) (.fork (leaf 0x16224446889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x110a1f)) (.fork (leaf 0x15629c51883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61cc35863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xd618c2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xce19431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744681d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc1c837)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1161bf)) (.fork (leaf 0xee1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ea1d432835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8a1)) (.fork (leaf 0x11218d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a839)) (.fork (leaf 0x10aa13) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239462865)) (.fork (leaf 0x13625c49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca19422825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x115197) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x15a2ac4682d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba3544e895)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x10f195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10e1d1)) (.fork (leaf 0x1e61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232462889)) (.fork (leaf 0x105169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19631461883)) (.fork (leaf 0xee19c31847) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2781f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3a472865)) (.fork (leaf 0x1a22c448889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3983b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d439865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x10f1ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c828))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x5602c)) (.fork (leaf 0x1101a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc79873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1942a845)) (.fork (leaf 0x16a2cc52835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b42682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10218428821) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744681d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x2022043f879) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762dc59833) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14227c4e89b)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0xf61b43582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x106151) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xee19c23827) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224446889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x16629451883) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca31461845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1161b1) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1141dd)) (.fork (leaf 0x15623c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x107145) (leaf 0x85)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f18d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d44c839)) (.fork (leaf 0x10815f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d2394628a5)) (.fork (leaf 0x16625449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c436831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d197) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc32855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12222408809)) (.fork (leaf 0x1da2c4568ab) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x19a32c4684d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc53897) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c53867)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104147) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232462889)) (.fork (leaf 0x102169) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x11a804))) (.fork (.fork (leaf 0x107131) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a228448889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437851) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0xf21d439835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11620c05803)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x4f01e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19426845)) (.fork (leaf 0x17a2d459835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1a433827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xba1540e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3344684d)) (.fork (leaf 0xda1942682d) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x112a23)) (.fork (leaf 0x1c22844f821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842c851) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61dc3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee35c5b897)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7506a)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33847) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43b859) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1d239c728e3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1941a825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xce19431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1161b3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde13c1780f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c48821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x11318d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1021842f851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c428831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13225c4a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b435865) (leaf 0x12789e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17e2dc4f897)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de39c718a7)) (.fork (leaf 0x115195) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101d1)) (.fork (leaf 0x1e61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x72064)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232462889)) (.fork (leaf 0x10a169) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239464869)) (.fork (leaf 0x1762744d893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x106a0b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639471863)) (.fork (leaf 0x11018f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c436869) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x10e1c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d439855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14620c11803)) (.fork (leaf 0x1622b4558a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b633c6584b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467851)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x5702e)) (.fork (leaf 0x1111a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1541a815)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de344678cb)) (.fork (leaf 0x1da1b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c22844e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0xf61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f636c6589b)) (.fork (leaf 0x20220430841) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3446684d)) (.fork (leaf 0x1da1b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec4f89b)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19623445883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x107151) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc598a7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1101a1) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1111e3)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12540d24349965e05b427c81e6863b0d4c18e434792ce062c4b6434596622b843f043439662058c13843418e4e068a19fc20d055d0cf64518966867725bc5fb896c867308ac5984337951a0cd60f28b2e8667243c5fa891286632ad459e432f93f227ec0d1432d923e24640d3432b95ba2cf2194c6ab16510c9e2b78538864b15c45748b3086472bec191432192ee0c82191c9ab13462d22183c30712b20c864bd81a6863f1abc594431d86a2068218dc11902360692188cba30f790c2e5988271171a09b2183cb3512aa063c4ac4305878a0f0c0d04303873e0e940d243019f863f4a0fcc1f91c490bfe0fc8e2285fb07e471042fb83f2387a17cc1f91c39073e0e78d3885ef073c69b42f5839e34d2179c1cf1a650bc60e78d3082e305c469542ef82e234a2176c1711a4d0bae0b88d2485d305c469141d383a63432172c1d31a150b8e0e98d0885a7074c68342ab83a63412150c00b19f90a661018ca4852f080c651428d8406328213fc203193d09ce0ef8c8283d307a4639426983d231c20fbc1f718c9081e0fb8c6283b3315410381d9188d09961038c4284c32c9c3284253964e17ca128cb230bbd091659185dc846f0c6c4458b3684632ce456e88a5149508961a684d284171b8c3728b48840b06bc3128618821f043c59541f99c32000470d41e783c22cba0f1cb2d0ed61da4475837d0bb2010459441db965a1da45e5876683af31ec63e80938c5e024c59a41d39a0206dc68141719a3e34840b7cb2f02de05c45988729167107466878b851a21073e69681bb1a5d032e34080cb166503e66768ceb197e2dfc66040e199aa03e466b400b8016339c66a8cd701fa002c0ff820319ce038464a8ca5196e002c10181df19ce03846748ccd199e32fc6608cb31946082c64940fd99522df465540e199ae33546458b731919002e11280e10406329c0ff8c9903f232240f48c7901fa07440e981d703b6073c0058fd11f9e3022005c00b182d073e0e78c2483b7078c61741d783b630f20e9c1d7189907460e88c5c81fb079c63540e1840607fc0ef81e903ee32ec65e8ca91956329464a8c97191632346428c7318ca03f40ec81d3188a311c6208c3501c230ca07ecc55189e314407e8204844b080c0ff81df19a2334c65f8cc1041232dc6528c970417320c63d8b6d18f908266608cbf19522de46554207840e30c40d48c32840f074c61a42058d722caa101cc9b037232720ffc1df03f2321a0efc1ff0406077c0ec81d318ae31646288c45188e310461a80dd1865080e0fb8c6683ff07a463a41f983f207dc0f38c6883f307a463b41f798be000c63041e998da06bc63741e783a2077c62d41d183ae074462541d783b6075c61d41db83c6076c61641e383c6079c7e78fcd180d079e0058c1483c7073c61141df83a2076462441d183ae074461c41d783b6075c61541db83b6077c7e68fcb1809077e0058c1283b7073c61041d983a2074c61b41d183ae074461441d783ae07647e58fc9180507660058c1083af073c60f41d383a2309c0e981d71f8e3f145ff41d7801630320e9c1cf183507460e881d31f923f1c60041d38016303a0e8cc1d039f2c9460c400b9642302a004c0091792002a0e6c009178e002a0e5c009178a002a0e4c0091786002a0e2c009176e002a003c009174e002a002c00516b2001a0ddc00516ae001a0dcc00516aa001a001c00516a6001a000c00116a2000a0dbc001169e000a0d7c001169a000a0d4c0011696000a0d3cb2716462d120d2cb2516422d0a0d1cb23164e2d020d0cb21164a2cfa0cfcb1300150676584800a83372a8c005419993c6002a0cbc9df0015065645e8006832722ec00341919172001a0c7c8b5000d06364598006831722bc00341899156001a0c3c86f00150616434800a8307219c00541818e7e001a0bfc73d000d05f639d800682f71ce400341798e6e001a0bbc735000d05d6399800682e71cc400341678e0e000a0b2c70500050586380800282bf19a4003415d8cce001a0a3c665000d051633180068287197400341418cb6001a09fc659000d04f632b8006822f185c00141138c22000a088c60d000d043630580068217182400341098c0e001a083c605000d041630180068207180400341018bfe001a07fc5fd000d03ee2fd800681cb171400140e38b86000a070c5bb000503762dc8002819f001c2db8004819b001c2da8004816b001c2d980048167001c2d880048163001c2d78004815f001c2d68004815b000c2d580008157000c2d480008153000c2d38000814f000c2d28000814b000c2d180008147000c2d0800081431604004409f8af20022045c51500110206286800880f3107400440778836002203ac347000901ce1a2800480e30cfc002406f85e60022036c2ef001101ae0c0800480d305ec002406782f20012032c1730009018e0a0800080c304f4000405f816a001202ec0b10009016e057800480b302b4002405381560012028c0a7000901360528004809301e4000404780ea0002016c073000100ae03380048053018c002402780c20012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2caa259c6cd165512863638b2a85c720d459941f78d922caa07ec2e301fa33d467b8ced19d603e425080fd19ea03e46758ced19ee1b6c5958cd719b633140fb8ca9019632aa250cb2902422cac66a8cdb198a07dc146cca90d2232aa07ec4a1051a335c66a80fd051a335425a84a1096607dc6638cad04fe11ec0eb8269040e121c1328c3f16be310225ac28d19aa12845948cc1198a12cc0fb40fd997e331407e81f6896732a405f8caa896308341fac2d705610d5e76c83f51db506f60de8b2c86ab0d541ab81a089571dec19044a5965e05a40f341ed965e058c0f681ea890f121c629428d851a337a1cac3951f35128e1ca8f9889430a3467041d783ae31fa23dc47b191d127e12c8b8704b912760aa806b04b50e9e74483a71d15126e6e087f71b85123e76c897d1db5123600281a4891737fc0e88dfc8913373c6e88dc11b8636d45d28dac87073a244908e8a868b1f8459842e7965203a45ba80e685bb2a3427d8b3885b30e1c5ae838280af015c2f88b2a85432cec14bc4f904e713445d784c8845b2cdc18b856108b108264bc8975169103c659b8313092a1172076cb2901e22d740764203966e0c5c2a9845883ff2cc413a826e83bf2ccc15b82ac83a72cc4325834483a307440e982e7165d074e42e8b2a83a32ccc16c82dd1662218459541cf845e08b40d041718c961b120adc3f712fa2cd20accb3709b6116207ac1a90b8d03460ac815b1659002e0e88489039e05c40f48d1d03a60a5c139800b03be07fc1018cfd19d633fc654820901ea32ac6548ced19d631ec63e80d10d322ca207acc83192e0a846558ca919da33ac6458c8d01ea1acc59542a1994a324c6518cb9199a0384671427384e632cc15080f919910a5e15080f9052e3334672800b19fd122669d8d4683a3356c6ac84891a9207446a5448983d2346417782f705cb34ec6a241e985ca12241468ce503d20a5c667448999f60a3466f8cd519ae33e46768b8119d50a360f48ccb199208240fbc1d9195d07a60ec8273196907661468489091607a40fb848703b1122e0eb8c80891311ec6484487890e2cac62785f118a1121e627805718a1121670580071c19120672280051c8d11fe72988cf1ca9113678589d11e1111162268445166e3dac5438f6c889b2cb47b584ef1ed911167b584171ed90e561ca8f97088a3e521cacb37072a3e5c2268f94872b0e5459e42999f6607347da40099f7600247de429784e632e414c847b03fe3252139c29708fe075c139447f88f6324a0ebcc7b03ae2ca40488c7c88fb38dc4538e3884cf099c598447b99160274646447999d633b437b86f1034d07967418e971d323a247458e7d176639d20f0c5cd0d4d019659781e100ca079223bc1a70372069223ac7f30fe20cb2239c92d169111c648589150bda064c0d389251691064e491819288d7189c3de44699e9e12ac7a841939252069a0c6cb370326063450d44658cde17342e3446382de02743ef826688a32cdc50e8bf1143d113e1dc83af034909c61388b30844b2cec27b8224889b155c225c445166d112659684e3037d111e3b28b2c888b2b042ad8b3c88872cac364838108831b540d34211841e08440d0443f89b213845a3443d914a25c221dc6ad165110e65b7825a886f09dc0a9825c886b084403d405780ae2cba219c495092e0692218c0c101860682217cb3512b22fc44ad438196561b2409f86c486070c0c1c0442d92aa2cd2215ca19166d0da64b8836912cd10a613b826e884f09e40d24425811e03a2211c6f30dea2d22210ca5f14b6296452e81a70dda1bbc5a4441f9e9e29847a8441d932226540d3441b97c2268220cc25716d2096a20bc4df1675105659d84d11762132a143cdc1050e370a209ceaf127e3ac2208c6f90df62d22207c6230d4d10363bc877516910ffe3bb877d16910fe646381a2874b0e9452a43959f2a3e5c1ca8ac516690fd64c68987034d0fbe6bb8d8c87d7370413e8dc287d3257459a43e5967613e41e943df92e22f6c4b742a7854e2cca1eecb2f03d62e2c19a43db949e2fd4529436d82ca0db208acb2b05b604521ebc7150e190f5659d84c887a7132459d43d19efe07247c043b593660ed21b4c14306d10f3e46189a0879b3d3c7a88a6b14da069a1e5cb2b05be04521e4c11516550f1e4e7833a87832fbc55a409d813a193459543bf9d563b020e2cf15038a3c5a1d6cfa107590ef65da854087771fac59843b58ce6230c4d043b195fa2cca1c7c38f1f550eb61c78fa88757296c52c8b48875319cc35443a595b62b445a4439d94a22ce2154cb3305522e74152417d82fa2cb21c6c38d16590e4e56e8392873719b430c417d830205f43b04399967a15bc1b243979e9e12647a843959f2a158c7cb4393914a259a1c8c98916910e3e7d281cb1f4d0dee1bd8b2a871b05cc0ba876087172fbc41a438596620d1457083470fce05dc0d3437b8d8a2f7436343798f421e7c0d143758cf21a9a1b9c9cb12dd0dbe599822705490db60b0876283d707ac597436b82ba069a1b2cb3d04260d921b4c195034d0a066e082811b850d3e5948841069d0d9e1548b32860f0c1c59a43658aaa15021b1cb39065e08c2152c2a51665056e0ad8721166d027604e864f16610abe59982db055d0d7e1188b3c86b314f459e434f965226cc33f86a686972cdc22c846100d2) (ReplayFast.packedGroup 6 0x5222f9ca5d14be069a049c093165117c659681f1007a06fa2f4c8810001109659482c308490b8616882e1168d179e59a8559010e0f8a2f0c5310bbf08ac11481a08bbb2ca4161808301d1176e0b485088bb32cb427581570379175604783e28ba70b5415e82b08b932cb4161814d0379132e4f584cb09b62cda2e3c035005d171634284b8880f26bc2038b34844b136c11245c389b60d3426745c19e623d0a17dcf251e020bea2dfcedd1ddd16f675a8ece8b773ad476445b99d1e3a8a134c2691cf116de7328e78890b399473f447f890a11fa2b1cdc71bb9156e6e38de28aaf14dc6d845499b3636c22a2cd9b1b6d11de23b8d8c85570aac6b445439a9e35a22a0c2ab1ac5122e6a78d62890312042b18ede890311f42ad8eca88fb11f42ab8eb688fb0be42a48ea485f30bac2458e9085d709a42408e7a84d311f413482eb05f238ba23ec47d1ccd09a629f82690a8a37d229fc53d0a86377a29ec5390a82372229cc5370a7e36ca29bc5370a7a367229bc4770a72363a23bc2f10a6e35e2178c2ab05e23592155c2e9055635421dcc3b9124e24c41d78476873718840d787950c8e0e6a2dacaeb11211116575872e87a32c142fb43019606223a177cb03126907660ec82ee840f076466d8207088a33ca174c1d905d20c0466e439587a20e522b8c571072915de1e885768b6715c42bb45b19e9a3d722d7cf4b1eb916b67a68f5a8b573d2c7ad45a99e563cf22d3cf2b1e75169677c82fe8b473b5c77545a19daa3baa2cfced71dd1167676a8ee88b373aac76145999d5a3b022cbce851d3516567438e9a8b273a1c74e459185ea39c20fccde903f1160e6f581f88b0336fc6e9457f9b7a374a2becdbf1ba915ee6ca8da68017002c6c242f78016360a177ccdb05d1076617781d919610bbe6568cc680133eb400442e59f5a3ec207ec0fd1ad9099607e8d6a801703f40058d6e83d309946a940fd8af60b9417b82ef01fa07a468d457b84ca355a2bcc2651aa900267d78008871f3e8c1c743959f260e522bbcf910729128e7c784a28ae73e3425143d19ed20f422b8cf6707a1121e7b2848688f73d8c243444d9ec211ea17fcf0705fd0bf678282fc838b3c0c0e2844d1e1d07160e28f1a8ac73b1c2adceb30aaf3a842a4ce8d091739dc240c47d1cc50bd671a82f485e738cc17942ed9c620bb223fce2d05d511f617c847f090238ac23e8e3a89031204724447f88fe395a0fccdfb03f10b4e6fc82d284ff37dc13f44859be609a217cc54505f212146f8848b1c0112162428e0e8a8b376c2a1cdc50a8336bc29fcd990a7b362c29ccd750a6f3584178c2ab1a990ba667882068557111429b82f105d2344c67782aa8a6f34ec69f444599b20c066568cc283af31040eb4299987e075a004c30100120a647dc400980123f02180c301088a0a647db444580123efa1e8c3d11efa11147b943d187a23e1a243c4871ef611147b8448787a23e1223dc47b1ef211147b7447b87a23e0a17fc2ff089a3c4a17fc1c51e3d0bf617e844d1e210bf60e28f1c85f70bec2268f0c85f7071478c42f585ea0bec23e8e4285f7120472842f588fe397a179c2f305ea11f472042f58902393a179c47f1cb90bb617682f308fa38fa179c4811c990bb623f8e5a85d70bac176847d1c790bb62408e4a85d711fc72c41f983f20bac2458e0885d7121470b42d385fe0b4c2458e0685a7121470a427f85fa09fc2458e0484ff1214709426985f609a42458e0284d31214708426584ca0bd407e8d1705d9099669d8d42840f081c17982eb05a63452103cd3b1a81075e13f847b03ae09a41038265090d14d62ec8041165111ce7ba82dd1eed11c677f8efd08e23bf42038efe88e326bc59a41938fde1fcc3fa87f108e2226c0d385ed121e064c23944658ade15c421e8b38886b06bc04d8434829306dc0b481488003000446588a110f510e60d7861f0c3101ee0d780b9013601ea21bc27702a610e421b4429835211921ebc1b707ad108e59881630851108652c8a5b08461082207cb290cee103a19ccadd167a2b9c57283390a710cfe59982b9067d0c9e1938b3c84e709cc59d42058d261e3c10241c196521aa45ea831e837f2cb40df8b8303810db61b68b2c87170e2c59940b7837202da299c541167914c629c8b3c8a5f150c59e448389062ce2296c7e9166114ae3f38b308a531f8c5984527800e21ca292c76b16590f8e1f18b348a47000443d41c983922a92290ca1b166d147e5268b388a3b295459c451b949e2ce20e5c1cb15e5146600288be8a2f292c59c451594a62ce20e6c1cd0b2d144e3538b288a23256c59a450f92ae2cd2130c09d04c114360b78b270e550c2600083088a17256459a445988b22cda284c1b702910f861f08b3487cf0f9c59a450783761d0a282c1af00f5039e0738b2881d303a459440eb81d62ca2077c0ef165100be0d4802e88c3118459b445788ae2cda22ec45d166d116e22d8b3688bf117c59b4503837e2cb20e1c1c3165913462688b3a89f7132c59d44cf899e2cea266c4cd167513de0db870c84d709ac598426d84da2cc2137c26f1661134e2698b3a89df287c59b44df8ece2cb2264c7611659131e3b48b2c898b1d8c59644c394422cda260cab5167912fe50b8b36897b14ec59e42ad855a2cca25dc6cb165512e60d78618896f1b3c59544b58d8a))) (q (ReplayFast.packedGroup 6 0x2e405d81a0893312642568b39034a29ac3b247a59dca3d5c77a8f4705fa1e463988f368f0714040f347818c52069a2e1c5010b85120e59c84f90905129e2538a6116711dfe34a869303451de604e89668eeb272c4b3476b82de14223b4c6231102068a1a2c8570689130e2618b36812721040a68b2c812302440494767965a138c3b346e98dd2000c0d244c38a422f8c2614767807e06f2181c34d0605052e0a5827708311d9600181a68ec7228c2914761966209bc5b8826a8ebf05343aec2c304a91d6e0a884588eb30c6444083e28eaf231c2ff4755965200ec20280ee887b272c21e434f9652175c1a740bf817e1a4459547539cea3a4c74a83831cc216da3a8c191034d1a1e343862e88831b4c220474f862e136c1bf4067837a019c2814749965607dc5eb84b28e87047408f8b468e8301d40d2473f965a136c59b871f150e131239eca87069a133229dcb3d0aa614ea39dcb3709b608b239ccb3d0ab214cc297821f06091bf607c82e90dca3352357c55907c5197e0dd81a68a1f2cd4561823687d32cd41f4850e8533197c14c86ae8cbf2cdc14c8f490b621bf432f41e988e6357c5978b2d1a961a940f48d671af5169614c865e8ae30a642b8447188e2169217dcf2108e20bea226c2990899071623881c48af311cc2bc447f8cd211fa176c66905d914f623981d70a7a378a179c66905e51646334859084cb11cc132473788e607a2155c1d708e60aaa07ec47301f911f60eb866908e611f476442eb88e619a40eb82ea84d3075c239866904d1155e23981d70aad14e623981d70a710be60eb84730cd20be4751454183ae11cc2a0453f88e6075c29f473583ae11cc29e8ddc88ef11cc0eb847685e311cc0eb82f085d311cc0eb82e881f311cc0eb80f88a6f11cc0eb85371b6d15ee005857a8b670a642d9439585320e522bbc2990aed121e14c848688f70a6423d45a99e4216a22d3cf210b4d0bf623882fc85ff11c477d82fe8e673c8479347319e423ca233dc6770cf6068a19fcb3305ae0cfa013c1bd004e070a397c16d04dd1cb61f58dce8e57204c40781a68e532a341e9472195be1afe55e86be8e1f2cb42928be3088d1766596803f05861762386ce8907723a2a36fc9ad0dbd1c2e6e082951b851c26321896a8e0f2ccc15c82a68e0b33b436d8cea8e0717cc4f583da8e0327ac2f984ee8dff2ccc16a82ac8dfb3d5c7ac841f1e823d1237dcb2d0b9a1be642684c48deb075c2398d5f08ed1bce27184fa8747101c4d043a187420e8c5a340eb965203ac5b480ee8ddf2cec27184ce8ddb055c3764425965200fc20284248ddb00fc27581c68a5314a45f583448c8b230446281a285ef29842548b38801711cc17b86ed1aba1bac322800a8ddb099400546eb8d4a3522239cd0f01a2344214cc4731675075e37581d70a6a0a62375cb2d0532010c0eb464583d203f20c7c6870c8a12e20c4c18f031225ba374ca7914ee069a372cced024233aa345c6870d16068a32ac65516611b8e0c7818912e100ce019802e8dc312ec07f84b48db31b5c36c8b48846f2cd411b86df8c5a10b21f4cbd507d11b7659581a70bda110a367cb2b0da618fc25d46cd96660b6c1544417882e2cda0c6cb370bda17bc0d381a30e2e063201bc037005d0dee595864b06f51b2e36f86dd16911b2659d86c789ba13ea362c5ed165e1b0e16d8b2a8d7f27ac26046b996660b5415246b792ce199c4b88143034d1ad657086b38c96259a357cf490b62197c356cf571eb20e5c79f8f44840335c41008d728abb37044008dc289cf357c245420789ce07662ae81cc81f3076407c82068d5739a473e46a99ae21dcc6b946a79e9e29e47a846a59ae207d46b9415f82be2cc2351cf331e891a7e6cb8d9e8d3b37044028dc2883b3b6420e8eda8d3714ac0bb83448d33085c10c81a08d2f026405b44939d623ae20afc64312da057c295449189261242344c9710286259a15fcdc1101e370a15ac2bf056a2d1a342c70f09ed19be3f7866e8a5b2cc43f8852c826333b46758131026e0692340c1a7064222644b9466f8fea2d22336cebd0cd73b44772407d80fa1412334ce27063238a2333c89912e2064448a46518ca20c844b6436f85ae0dba332c899122919465ed86430ca1041e2628107098d198e79b86619e8e3d5a0adc15b0349197e2d9847b071e15cc17283ad0011197638f84c8892312445a3465b8fe6069a32ccd9f1b69195e59d84f907a50dae595864b12da0d1c1b584ba8cab1fcc321852a8ca30c840d3889912e1193e31084b88c9b12dc5ec81f68c6f2cac3698641097518d659e821b0c67156425e4631966a2224567842c8acb159459d462f8c8e12e2315cb291376175c313cb290c5a213428945658a020f4a225c5650895187e497892b1691186e59b84e3165a1c7c54384ee8bf717ec598461985ba133218cc23706322cd230bc9a7136a0eaa30ac2dd0a02242a000c8830001184e271803f06fd09b61358b8904d914b6392852c827304ec09c8b468c232ca421085f30ba20702307c87d1126148a1edc3db1671183616a82b08c170f9459746098e8e1d140d14607829a14221ebc74507ad181659486290da60ca2301c1a7065a226c48a460193da27bc0d145ff90fe148a2fec4db09f517ee31f87f307770eec5f3852a8bd327b42f44223844605222fbc1a10422) (q (ReplayFast.packedGroup 6 0x22b62dd85be84bb109c0d2808d04b9130e59b8a5d09850a0e6e082831b8522ae6cb83eb1b3e1eca454c0bf1656335c37282f0912f139426645238a46068a449c15102911ec605f8b2b19aa1c1417842e9884e09c2146c0bf05d21ec205fcca919560a3405f8b2a90c736846da886291232044740488f8aa614ec5d0852e911b37644178dd691171e343c781a291132cec2c5876885d30ba407c870519ad22160d781a29107192c4b9476989c613321f4cb3507d21da4217487b873a2fdc28a48798be61c6c228482196660adc599821b054d03c659b831301e22e1c230444f9d12113c74547f984fe372c6f0465f9d12197c74542d38ff2141a13fc84f04fd07e6427857d1b7607e46e785911bca165c16983bf1022167474087e71d2e16ac75488210b4911fe427847e90ef213c1694583909e160a43ac84f03f10bae42782ea84d3213c13442f9909e0be22d8c4db16750a6679f8b3905ea3d1c14c85b11e661694797841f1ead21ce59982d50549153e2a781cc90e32ccc2c5886890df0adc30646638d722cc21dac9d30769166659e8ac309810f5628083d483cb39a474181e50b263aa42cc8ebd0b3a3b443f38ee50b561fec33185a4892f2cdc0aa849708bd1a7e6e7848909361a7a12ac56104a90c96192856f0a3d21b627284db08a121ae59d84e309f521a659986ff16ee1ae23bdcd710ef635ca433c89912ee0f7a432ce8912623a2a431c3eb1b950bde27284db097d037e17b80de8f93041c3e484c690c315440e6485f9672145c5fd851e908726a4461841a89333d3c7a88a6d093120e64d488548f0320e44218b488c27101c4d486128dd31e0459a44a7800a069a06fc4a70dd1036e06d80df06fd2176034846090b7191c25a4859858e074415647818f020c1a3e3c0890f8d205e59a8977102d120e59c816d090521564e583ce84f709ec13a8b468c0b05bc13744398c7a10e208cc7930f2a068a076cb29023203b221dcb2908762f2c302484f9bde0b1c6f640fd81fa357c6b344999e9e12647a84849966e1c7c4448845897e10ae5fd842a9077297c59a85f30c520c1a348c69107a520de32586e08c672cf41828632906b2ca4202803f05cd07ce0f981ef168d016e31184b880a70694213808d009b014c02d804d016d208675e8f571da23d1c77287fb0f21207e6a58543165a35ec6be86a51aba122a1b7c36f16651836106860c8a57074416a852a9037123c770443196660ae421882a68da72cb42e886d2872326041c84819811e095240bc88707d1205619081a7113a25c2369c1010e1d10ee59486290da610ea1bdcb2b13aa0dea2c0cb33054e2dec156457d8b0215f46e08dc31b7236b45d28daa8e630ae42d4c21b0561169e59b83ab16922b24290447188e216a217fc2ff0b510bb617f85a684ff09fc176426584ca35fa07ec0fd1b0116a639885a885eb1cc479c42f385e619a417a8e7290270bcc737481185e639b217ecef705f91a4616e8b3a8ceb02fc33a8b2a8aeb2ba42ba8b30859702fc3488b2a858f0b1c59682cb109e2ca2347c0bf0d1e2caa34bc0210d2d1c0e3818b388e031c0459b480f8c4a1a1a2e1c5c31675175659a85610ba91cfe271873e8ddb0b0c37646f38de62cea390c72116791b5e33888530dae07da000c9ed0001186e26d861a8b8b1e3c31285c48b8f0d4c2e34033809e00ca32fc927089e24c432f4499895e12623d3c7a7166518ee3c4861d0c7612e2103c403040d1c4e3c687130e8a13da31cc78f0c7218742e24225844a2cea405c319164622322a1c5790a8520262c78b3a8fd31e243f445298a522cc2403c3790e41201659e858b0979200e55e8b3c8d7f229459c4683967a2b7435f436795ba0cc2062c9a108360d9c34180c516511ffe59d831d0ffb136c27d47fb9dea0bf23fac647067513b627681cc8fdf0aec1598b4681df2ca401a80ee8e2f1c5c27b47eb96620b540b482708a372ce452e889d0a351fa631287aa8197031c06481a0817f02fc0658b288fcf11c42d34033817600ca3f2c41f167104c63e283b7168d0146098848f16690136026805104b103b6594808901d91f8e46588cd0f951cce77081c58e663bc40e2426d804200645988427013209b23f0cd7107fe35ca02ec26d1661016e02d805f04b1014e029805d04b11f5e5948329179610ea3eac4f9167112ae6b88d730d5212aa3e5c7990f2e068a3e4c181034d1f1e010801f0032109c34b41319db20ff476d41258042007c6768ceb02620494594870516550ede74483b71d151f1674583b31d111f0e7448bb31d1516fe2df82fa8f831aa438643f991920fe23dfc055165d1e0e59787828ccb272c332458d8b1a2c0459946f19656274c25a412182421bc459446fd8dfa1a0c65580f919ae335438280bd197e0ba237ecb29198202fc65586fc8f7719e431087890f55096e248812f026a10ca02cc25500b2096a3dccb311b56126c3d9cdb51b951be659685d70df11ec65948cc10df9198e39886628dbf274c59541c7807207c40e342878dbe2cd2140c28705022d1a34bc31b0d2d109e13b84268f5f2ca401f82c301cd1eb659886e10d360daa3d5c64909711ea601a837e862b2cdc2b08315069512266e884891b5636d23d3c2ad16ee0a92395c5cd01e915762ae869d034d0c0e6e0872b1b8500ae26d8302805300a401580e68ecb) (ReplayFast.packedGroup 6 0x96209ccced027233aa2a5c5670a9527464b488df10ca16dc18188ae9373272c421499b96722b94452885e9313365c6cf8545131124067698ee491a7365c29c88af11761cd2374c77f0fd119de05a80af0dd1160e33b890081bf3d3c06f8f5085e7160c179487590ea0bca2c8c5830b210e3e43a859085cb0e3c172459b91a6166a498c8d31d7d235e4698ebc84cb099446b40fd81fa235a43bcde710ed23566be88d4923b26e459e4917923a2ca245bc9311679223e165891690f7223c59e4697803e1a5a18ac021003a0c523c3c9ef0f0d18c63188b3490c721ec59c46d78dae2caa3cbc79713de1c9c1eb4075933622da02fc05f00e9158e43188b688ff158c23f41d79d723b4c77285bd03ad07962a481e4868b2cc4325834482c32ce443d816108a1273659c8a5f0e4621ea4e4c5550979271e7728ec51da110d6043843480ff025403f49c5967221ec28e8ae708c51cd639a847e927f24fc7a749c39bae14122b9c5730a3126f66e5855a9337266c43149bb9d8a3b3228cc3210be614640d3453d800a109a13fc53d04fd26e62a983050a5d10de2f9851c80a710dc2ac80528cf319e433e81a2936f038c0d144b796660adc10d82ac88872cac22084b7088506060c0851e936b167476889b18fce3b944d2c7fb0cc33cfc59c8b371e5a107c330499f87de15124cececd1dca075a496c0b51259158e2ab83eb0ac5146644e88870a3119b6469866d0ff507a60f488d4903f207c46a48df9d2a237a4cdc9931b95266666b80f8824f33b40938cea82570b6c158412999d604a4095499780b6068a4cac5fb0a5a069a4c9c49b1b5924de49b847e91372ce452e889b0a39264617a8f4684a7015c12949378946158a3c3c787126d263e7448e8b10ca15ca289c5ed0e910416082851292c7352c59687c3965e357c35289628ea7237c3e18752827733b409d8cea931322dc1f58dca826704cc12d41ff96620b440ff49879bca21da4b7cd7b11a9119e233845c831f18940c749699d26237a105c20b0be5258e24583ee8f13087c11081a0831f1e240c7433f966602f419f493f927e3d420ebc7fb1dc2075a3f8c72514be1c743f8850683cb156c0f249559d2e167446987e71d7a16ac768895484af095c5c1825892c3086c6eb495f87de36820ebc1c503ad128e1f78548875b128c1d645b98b6e197c2dc495d9cd639f24adcecd12b33a4c46f8eb892af0a44002855c916f368445b49558f4a16924a9c00508f1254613f8da11bc222de6d587b91b6a22da4a7cecd0e6514166f0827e80ff01fc282425f884e097a4a6ccbf16522cac66a87050aad04ae0958b4689d72cdc2aa815709d6116229fc53f08fd252e59b84eb05f119862d587910cc2169249fc4ad095e069249bc7270e2d171e02780bb0b8d08a6114879c8bc70f442f148618592102c43044b1817a0ae4258475b966e15543ad49358346171632385c485f30be459b49318ad2152e2a58532925f16dc2dc492d815e0c8432083c6850b37041428dc2925702640d2492982a21422492ce890c3e3a2a48ec5d10daa070248dc2d51661117622e8b36859f0b3c15982ac8e1325ec38449018f32240248ccad51691245e33f867306de2caa483c9d31341041608283288f3708543cd82a7056e2cca482c9ad0a25240e08680ff12192406324805a91ff0c84314842e8c6318b431848fb82de034428448f99666083437f48f78d9e1b72479c0b30db923b613a827091d7205c37442919b820a446e144b797b212da1edcb390be614741ed889b11cb1c940d348e3813a09c2470c14d0a11213e440888a8e5b1c941ed40458372069a018c031008909a613485b88cd324445e88914850f22041434573924e069a2a6c9cb1341151e45289d50c962b944b344fd82de0f6a244c573075912064d68298874313f41d04473967a151c2b4853285f7151c2a68b46853319cc4e789a083cb3a7c24481e483af122414c40bf9d3e02fc396884f05f619a40eb847309023bba0fcce9f091207e237ac72d017e1bd22d2c4890b4916e674f85b88a7b02fc396853c8b373a7c2cd43bf9d3e0efa155c0bf055511f674f80bf0e5a213c23e4269817e1cb41344557817e1cb42ab4539817e1cb429c4541817e150229fc0bf0e5a14fa39ac0bf0e5a1cd223bc0bf0e5a11da178c0bf05e103e605f80f887df1cb41f745378e5a02fc29b457b8e5a15ea005c72d001636546d4438f89120e3a1d6c4890759237e74f8ea691af1cb46c948d58e5a3642469ce9f1d5118c64dd863091a32754464c5ef1215231e452851c808b0114017452f967a14bc5d084bc918b2b9c4b348bf8ce2110435848bd92ca016a32dc7f10cb5053e0a7850885f3055c2aa845885d71cb474f80bf05d616e43fb82f891770fac6d548b9800e2d1a45bcdcd1b2e152245ac72d017e15041f786eb08ed156e2ad827e84ab054412a407580ea01ac0d247f78f8639d2244c48916723e745738f9e89133e742ba8f9e852b36ec24442858fee0a145984291852a0a440d2479d829e176a396cd87042a3622230cb3b09c613ea10ecb311b5a36e43964215843a2ccc3ce8215166111762308b8708b922ce3c88f469163232c46681a28f5310143d4425d966e0c5c0ac4027804e10dc12e48af8ac611fa015c1a5007600aa29acb37062e22ba021c53500862cb2457c55308c1)))) (q (q (ReplayFast.packedGroup 6 0x16c427d430d919e118212dc165136d056e76d805102b506b65958441034e190425941ab966a0c5c2ea4133861a0f8a096c25b026604b421940e9835a06ac0744a758d32077a0ffcb31042607fa539c16f03cd0ba61748b3094e32bf459e43099676136c27d40858612068203dc08500f529be4e58add114a1a220c5c18b03222432534cb011665299646781be811b023412b4a63966219bc3c283ba94c33d5c7a387910ff629564dd8ee6882f2a1c20b498b9676139427d4983841a05442ed487f9306262c5a4476390fe1d8a529c215044e0cc223ecb3d0f162b7c19840bf88fa16fc05f8a51891e3ac21a5cb37034a0c4c1a54a4f80ea141250ec9cb07bd0d3e59b830f02b10246048808f069d0f263bc83c890333b8c0e246bf89f21afa21fc3fb087d0cf64e7833c85cf2ca4202803505cd1bbe1618818812b14041a686ee80fb025403e404d8586109c026815308310156597850100aa28720ecc40903b128462bc8b2f1abe359c50845379b3e08746dd869e86532ca431689ad06510fb618b83ec80eb0a342bc8d6712de368429b807504fd29367ab8a4b88f628e22e4cf2d0b9129263c784b8948f15645808afd0a6528be79f8a2f1e81082e59585f3041617b40fb4a4589e613324c9c53913251cd66d687349487275432089728ebb020c3ae48e591ca1fb2520cb2b19ae1b942a04a3f967613e42684a3b95522a9c28e4a398aee12245808008840322842ff41fb9ae235cc597820103f5231645288c489d322944ea890a83b313a40ec4a35849208d42c04989936619fc42a48359652023c161883484ff0a342bc8d6712de122c1f789891b2e14e413f88bb0ab521264248b368ebb055c3ae485d90ba116203fc1a10f121d9403f4a078e3227d20b1c163140d28ce4e7836a89872cdc44384c2946305d442f4a2b88821f5a514c3bf0b392186598821300b916162c28860944f126c0fc4a258f1218ca1b5c6e106d5288e354877b034d288641e871f098d287e59b871b14be114243cc8790a31286e1a68a1a943b0b7c2524a1b960214041e94a19935a23aa50bc16f10bd28563c489c88e132b943844849959e21224adc64b166123b637d81a291272bf459e4849966e2a0c424404d884e01340d244a1841e224a215c4b317be1282108c1a10422224a0fdc1fb03490b4616888ec826b04bc09a81a484f707144ad8ee084b32d1c13d82c104b10bde21582f68fd30b7c1a442938d261fa2147c293051e06920b6cb3105be05b2508c4e7141f1bac4b74a099ebe11ea503c1fb03d528162e881c102161c3a314c611084218a43eb4237959e08da026c0890099280632389668417296452d820a93bb015c02a84b482db2cc42b7816d04cd12fe59b893b06421c6c25f472f966215bc39749c59b3e1ece3d9850490c3138443048a98c022712273c54309ce23520b8c85702e11fce19787628f43162c05e87a082d7087c0b589288f9b09dc3e646858e461a123e6c15508311e8616d87308f3f372c43b446b8fe611aa3cdc51d17ce0e720e1c1c316751c8640889dc8bc7178c12943bb87762cc20e1c2f90385180e4618b310f0a180a0e1cb3d05ba2bf40e142dd85ba2cea0e1cb2f038613e459d46c99652330445441c396760be40e143db9d2e166a0e1cb331676163c5978b3d1676140459c8b2d16662cc41ed8b33165e2cc40e181d50f9a1b221edcb370bd21c844f587cd0f421e7c1bc879b03a20b6c45882cb1656274c2f783da93ff22bc24d88d2921f234c2ab890e93fb0e0c730490f893622ba3a4c2db19a91b2659d8b2d166e2cbc59981c303aa077c10c8217063a1b220e1cb2d09ba070a1edc3db121e04343a441c3965a0adc0e147cd96662cb417c8721042a163c0ef43db96561bc431f87cd07b5070e0ab81c2883b02bc20e49e593ca3b924fbcb3b063a21aa4f8c64912e525b659e878b0b3110c634c84308abb1574001829092d725b45f9896a85f32cb40378b3709ba0be24f4c9ad111e15324f3c9ad037d26d659887850f6a0eea4d2cf8b0a5e15543304129825233b24c9c55b132609fa483c87705e5180e4e988570bf60cb430185ed0665208677082fc8f5f281c28e412b817a04aa36fc14d029108ae4098e8080f708ac03d4081859a153a037cb2d0b1a01bc4d488c313720202309c7050a7d1726498859b13690ee63f389a48103208419c82cb01010ce6599882116f612da0dfc673120d020636f89a080f3073c15e82b080df2cb44f882c30b1a2cec271803f13d2279c16e89f70c260d342e481bf00ce0c740418339010602042718861007e13d411089cb0836101c3d7837d00de01e45a38afd0a950ce659c81af1396229420d8915080e17741be82e700920ee4595833914be27ea309cb2d13e227a44f38b3b0c26272c20d49fb91a2180428e49f793ce27a433f89ad0a9927d63c2865b0f7927ce38884f68c3f3a247458131000e187a4f8cb2913d219fc4d689e70a9927a65968b3b1666138c2c6882113d200fc2e480c1063a21aa4f4cb2d0b1a2ccc41084b716f62cac4f38b290cea26b448342e596722b74463400985ca00224f3c58d165a233c23046e991961ba445849e593b63b42336c8110b3a3a043f38e970cda19824f1c7b90a0904ae15e812a93c303e424549df8c821b424eece8113b73a5c46b49d99d8a16ea2b3c559011e) (q (ReplayFast.packedGroup 6 0x24c4fb81af167a2ce4452806d166e0a8c08b89cb05460a7c5008b2b019218ca08bcb35167222944f4831d0b6220c43948a31098d024e05180a900da2cdc151829f0d1e15d41de8b35135a0fa441788bc80b72cf459c88a5165e01b459b82a3053e1a3c0db85db01a2024c02d8d5f04ca002c37e8a111b4a15f44e58eed165e0a7c2ed809301a205a47c58b39114a3d7c59d83eb016a01b4151829d077a15d4762811705460a7c1de8575139606dc59c88a500da2cdc5008b39114a297c59d88b104e61c5c3b941179656015473a879d12ce02743248113022e09c46d6821d062209e46cb88ab11c221dc4c48b2d1a920bcc73086a90916197c40883ef0b2e3a042a48e970ab6166c7348e7d12d224c42e4849307711e7659b8b391676297c45280d10f3a272c0498b2f036e22c430087eb05ba09ca3f5c85f121605d407180dd0dbe1c3a02dcb3513d226b446785b1061a2334458882f10620fa4394805b098e25945184493891e124a3cec4ef12b614723b9c2dd13f51d8e59e856f0779157e2af84ec8c0f05a4303471784e6140459746d18e4627ca336c1f50ee62cb21fcc1a307f21d8a326ced907e63b6a099cb35011e156409941e780ae0b740f345638e3e1db2274cf2d1b5a158c76288770cd90d0e3268b2a84ef29cc38b420784ee0d0a0f1c87f1db501b6151829f0d1e2a54467806d165602f40638b2915fa2cec5d781e304e60b743ff8b3d062e0ef42ba820705422cba103cb39114a1d6c42f816f1251078e59a89ad0a9901b657e8a95004a0a8c14f829d0d1e0a6c0368b290182274c3ff8b2f05422ce445286b313062cc2036c06d069a2cea036c8cf167609cc5d7882f106220ac41184e905ba274c59e853b077a0c5c10383050aea0a64333840700da2cc40af864b0d36078a274c4811669078e0d384410bda1b42036c57505ba199c59e84730ade2ce445284e9165e19a434489670d66015c2f685db0f3a05a404e81eb034e034459687eb0ee601b40f183b30d152a6616e84d08df32a0c38f86f891b3236c46c84c4952f26cc14c4953824a1aa44a981fa83fb07f45a344d589b6140426a4a9585460e023fec6210d0d17862ba8ae10a650e063fe8b3a851f0d34597850107a50a2e45889cb121505fe2ba8add0bc22cf20bdc17b02fe1ef2144c28f05160a3c144868a85171a2c14581a483ef0e040fb810d034d2a4e38f8a4e952316344df46958be627ac2904003800622ba266c50109990f564b486951d150a161a683d480070a140014a4d9e8e16b45264a8f97d21322546c0f9051a2a1e66a85c7197d2a160a880170f12155402c4971965627540b843399666162c19c403786a600da181cb3b09b6134a17bc41705ed000e24d83031662000c14181a4913b22744bf897086ab2cec1aa856494ff2cf42ba8ae50a66089c5984a7b8c8625ec4b946039662180c42b852c94c32cec1aa83d294ab229428f433d8c962b9419e4589967a15b459e8589044e14ca022c6a9008a07ea3cdc79b167128fe0d1889f0a4527461ab800302b5256e27282dd09a1226619088991439247e2ba8ae107791a6626e8a3e8d1713cc27f8b468667247c19945cb937e134416e851687ff3d7c4df866081eb172c2f580f480c7272c466868b13422cbc57e83ff13d62cdc59d8b330b86229457f827305ba23344688b2b09b613ec1a8895b05ba23344688b3316562cdc26d81a90d322ccc16d806100c61e9c59489ad045a2cd234cc6991251256e06586cc9097007c38643b99e5a3b4c2d18a5507710ffe42589cb114a0ffc0718b3b15fe2334597861509a1169675c8ed30b461f9c2d58a610b49212e59d8baf15fe0ffc59780e3119a22944e5861507a50ffe5978b3b15fe233445289cb15ba0ffc5d78a3f04e60b7430a82e5046217ac0bc8368888f2cac0e882d512b612d21ffcb3b15fe233445289cb088e2bf457f89d1166e2ccc57a8af900ae03742f78b2b05b629ec05e8b29134e21ac32b872913162cb4172823114b6185c0b7884b07fe07aa223c61507a50ffe1ff844694f72bf457f86cc93a32cec26d84fa86f70a9443981d106f62cc234ac96913a2249c744468b95fe2cbc05280a70d162cac34a82cb0d99149638c87730a491e0e0b787828723190c1c8897294f307144ecc9d91dc529d618e8308949f2cb430484c48b530adc2d449c98aea2b941b28b30937f2cec27c84d0934b2cec50d40ed96521d94076469d93922cf22bac57515ce2ce20aec3eb0d3a2cc20a1c15d028610aa132c2651ae203f439b8d4b1a922e6c6b94251966a2ca420289be848b010c1224041965201041284993934a2cf213fc99304fd28165028b2c897f24e425f447794ea2cca03ac47700e9285623b8a4e8fe7285459e47e981561fca3b4c7e9165d08064f682008ec727b43b142d185a22cc20b1c163165d152e2a58b3c82e305c459544098ed22cea040c40901011b7e10786de8cef152c59e4531819a19da1decb3d077a14c21e0c3c1167901ee1e2807a80fb02e403e41d9859a076204ac095167510ae2158b2a82b7056c76c48fb803a00640fd401f8046007c0fd42fd85fa3b84771848f1d6216ea28ac4ef11f6145253bcb3b09b613ea099c133166910fe1f9843e936f2ca442081048d672b94359464183760d5a314c6291651175656e89708b63233c4c54433919e) (ReplayFast.packedGroup 6 0x290a278c2df05b61ac21d5c4f109ea2d1a1bcc7a306f2246c599403d807a2cb21d2cb3907560e9237ec89716751906320815a8de32cb42e6870e83c7078c76c4651914a1dd22f3cb35078a179a2cac5550a65164e2c985950fee3a02019c03319aa03e440f89630ca100ce0f4865112c60a3465f8b2f165a00cc11086f1063a2cea019c0330f1200543788b2d0df91c464e988a11162242a37ecb3b063a1bf2381cb3b0a022982245c28d09151c0659d84e3137d1bf659d84e30b1a13ea378c00f002e1e2211ac8110b2e3a041df8954837b08cc11a81bc8dc3359c4b746df99821bd2367c9870436375a358c7b91385194610d82131bae25422f0c2dd07a517261a987a88ab7241459443a9965211041d44551908a2cda29fc0f9051a335c1da8cc08a47272c44f89668a43225443e852289df26b42a644e99b72373a249c3f1016d112e165883886d31e5c59640458ef60112199cd9707d614fa14ec0af05390a8e4d6829f8c5a1ac214ec0b111e507de59d8501069a10220b9c6cf018b17cc3cd406d877a210c59a405b85462cbc24189cb05462cbc59d827309f22ce414f82a3018a2cbc0fb868f00da2cdc05e8b2902e60da457e8eed1676016c14e83451046398424988cb10623e2c59e8b291ebe2cec59b88cf0b62233418684fb09c2112c2ba8333077a281459a444b931e39d465f828d0af203f40058d4909ce36942be821d0b22165c27984ff05ba2cc459b885f12ce10f4231844b064215a41ab81a71d6204a444d83bf03b613a466b86f489270b7430a891502060ccc35b44839676229459c84f904e5112e5968b290ba20db40d1811312060c7a1b4c29f05462cbc0fb80bd1676016c0368b3704e613e459c8a6f165202bc34483338aea29fc1de844b14322cd214dc5ed066507de57e868f00da2cdc02d8b2b139e0a8c13982dd16762cbc280829d053e0314598829b16722294241830d09de232c46685b109262cb459c88a51656273c1de8575022e280428e81a30c121c541b48107103a07da1b4c3bd0aea2cac4e7836889272cd4190849289df2cac2f681f7121a20a440e810902221c3a0fbcb2b016617b40fb890c89072bf459d8b2f054609cc2808b2b139e0a7414f80c516620a6c59c88a50c2a17b416e88d100b601b459b8483077a2cd419084939672273c49687f5078e17cc454448396562ce445289cf0aea1ada14dcb3b09f209ca01ec03d03e2140a0f2ced91db60fcc45c887e818b272c0f28b35090602f459489ad00b601b459b82a3053e0a74347829b018a20c441188cf10d62814475844b0bc21942241c1e5166a016c3478b2b10ae192c4e786e106420f1c1518b39165e0a5c59d4345936621520f2c2a303ca0a8459741e583ca0a7c151891f105e0a743478b3b09262cac42b864b068a2cbc2418783139e2772241c483167220bc0f2829f0546247c2498b2b068a28dc0368117166d124e0368b371672120c59d82a3053e247c02d829d0a4228dc2498a3d165e272c1398551139627bc27788b08aa3185448a81030d6d148659c8b3b13362a645d7872889df19244b344938f7e1e0a241c2a309060b741394483853e0a8c48f84831672229428e4483853e0a8c48f806d166e2ce402d8b2f167609cc16e88a513361c9c28089cb05ba259c1b486491162185420ac1031229079657e81e487df2cac42b864b14650fa659c89eb11350d1e32589cf068d0ee64e786b283cb0a7c1518763123e01b459b81e505ba09ca0f2cb39114a272c42f87df12cd05ce20a8b3b175e159202dc05b16620a8c0368b37167609cc16e8b2f09f22ce4392899a80b701b459b82a300b62cec13982dd165e13e459c809314be0ee202dc05b165202f459589cf00da2cdc151829f0d1e079424182dd07de2cd459d8b2f09f22ce44e68a5f114a17a41ce851d07d205cc53f85ef08a2112c0d185b10a421fd449c854c89070a8c13943ef8ec60ef459c857514be231a0f2cb3d1676079445388a5167215bc2418b2e83cb1a3c14f82a300da2cdc02d8b291ebe2cec7c58b3d19820a342bc80fd001602f45958cd51dda0fac3538f2d07de15d41de8533166a3abc24789b91cc209cc59784f909e613fc59c8f3f13de27b45728dad0afe357c5088da5043a16441f485ef126a365c45588b70aa221dc09c8ec5102222d40f243ef80b62ca405e8b2b00da2cdc1518b3b04e6076c59743e984e62cec59589cf0c2a22c4323882b0de1076e16e84f90a022ce408bc9ef07d1016e0368b3705460a7c02d844b022e2ce452f88a5165e2cec139871705ba0ee459e853314fe12f4192851d0e4605cc0ba8a0307d22cac06483ef061a20c40ed43ef904627a44188b35098e1b7c18243e9939622945008601116223421dccbfd05c9016e08b806d0546024c02d411785462cbc59d84f904e5024e59b8b3914be02d40588add13d61c0c17281731676256c380405b80b62cf40498b3900da2cdc52f82a3053e045c59e88a514be05cc38888b113d22cd41de8633064a00943944117822e0ee439188b113d218cc59a43b9967a2ce445283b9119e27a459a83bd064a0b7413943b9967a229459b898b0e5213bc19289ef077a22c44f48b34822f2cdc0d480250c02262c2774093967222940368b37054606bc57e809300b62cec411811702e6217c18e8728822f06bc02d8b3b0546))) (q (ReplayFast.packedGroup 6 0x21761f58644855f2ccc2458d49056e0abc424cb2b19aa1c142a0481f92de1bac07c481389461bac29048118cbe1fa623f892e8f8727ac59e858d165e1ee659d84f904e51ece05188b11191173e5968a830b9d078633d884103c11e8e02d82b08edf2884596475d8a8a08722e7c5cf10fd19166d584a28bff233c1a689cb08290b4e52f876f05a5117e32285fe88b7117c5d5845a8e8314d442e87408e232cc46d683eb1b6a1e7a37ace6113b61b443868e7d003e0a0c734895f0f6503e607c88d51abe2782376c4e712be207c6a441bf8af606fa288c5430a8a15f445c85108dbf150c2a2857d043a14420b9c173167109de4f78276855722f415546d19d32235a358ce991261166e74c859a8b27204c2c9469f90263a0a303c8110b2516564088e828af3373443b45059b9a1412132c2651b4515261328da48017099400540fd81fa368a2a2c0fd1b49150e07e800a8a7f1bd42a245218dea1522273c6f51b410a36146854289ab0a342bc40f981f2150a265c52103450bde17b8b368907132c59d4449815a1c42223c34d09a9109653a8b3a84ff22c451f407580ea09fa1b0ca0516510af62ca8b3c840f081c5984285850a2cea15ac0cf1131093e56e8a7e841f0b6c2234201814e1fa2018c0c906a600c20e7c9ef0da106f610786068277273c50040e9801e2a1203cc8c1040101b60368d5f04c901b60368b39039e01e46eb818f1cc206f41278da1131233044e588a50d661f0a036c53f167a2cec0e780791602063c730806d0442087c18e8b2f07c901b65f08dd701d20ad459e8be1160203a409d856f07321c3c0368b3713a618c466087c2856b15e407e86b0849f227c6d28875052a261a0e7c18f1cc22f840748a10827715e407e8dd7166236ac3ae8875130e284434f407980b62cbc59d80791a921cdc07e882f160214fc59e818f1cc2093c5958cd501f2139c1b0830909b60a14467835306a226fc13981cf16720b7427984ff13a60af403685750c060b5423982b1056a04ec54b86de86c301e41278b2b165a208c4188833031e398459b871f11521e8a15ec89f0906368448386710f71093e59d853f0f422cf2074c0f9051a335c66089b30f4501e6597818f1cc22624580853f167a03a459d830906a60d44139807903aa1bb2074c0e9031e39843808b391092109459a40e996760af401f853f167a063c73084490ece1cc412781d501d20d8444448a991d2239c26241bd913e06f2265c4cb0cae2ce229fcafd0a7d21fe596883d152514fe0c78e6110fe14fc508487f965e2ccc6ec8d5f04ca227c6d28875130e22e415c84ec88fb27ac23e47c39abe2cbc5958cd70dca22d20dfc57d037d06f643a81bd130d1ac6241889f0a23261c43a41bf8d6221d20decda50439063e0c78d4b0e6e03f40df859110fe063c59681bf071e375c2c8803f0a222cec27181bd0f8521fe6cb8da303d214da3e1cd4b0e6e03f45968b2f03d204ac2418cd501f21f0a288cb3b1bae37642c58afd167906fe0c78d4b0e6e03f40f4889e831f063c6af8264831f002c288818f1152063c0df838f0b22376443f818f057206fc1c78dd916762cbc33884ed167921fe6d5869f10fe2cea454cb3111520e3c6ec8afd167a231c59d45119b4615f41c785910a6e376446f8dd7167623442888cd491bf2bf459e48d181f22842463c671165d22f607c857890ff2cbc43f87a115fa2cf243fccd501f22842338c2b90b16016c30644839b4a368414a41bf831e227c3ae81bf05722bf459e8b3b0b16016c3068b2e837f0cfc66a80f91421063e6cb8b331bae20f41c7889f11521e1450880f9051a335c66088570ce20b8c59d8b2f151a2bf43a28b011b2e063c59a87390aea120c43f418f831e26b445881be89d32cc46d683eb09d122e65988dab093613a2288c7a1165d062659a818912ee1442455c31305b122a66d68b3100160fac2bf489f801636942be469f9b4a36e434f48479656335c37282aa8ebf09946cb800b1b4615f23aecdab1662002c2bf857d0936365c6d144df89be2cb2144ce891d161f141d782888cc725a4205870d003e11fa29cc663165d069629c81a48e6b39d473e875286db2cec1b688468ddf0b7c13846b7882a1ada1e4c08f0ab21bba087c10f13ae0f22377c21f0ebd06964ff873482a7005400687890eb900e637782c302a6069418d8038891b0494093848d08f101ae03584188b9722842e5481b8b7a206a423c4e509f5149e4238526912f2cf41828634912b233c4d04883939e106a43fc64b139e259a43ecbe105c5211675885bd13b120a659980bd0d99105620a890a8bf72cc43c288570bf5207e3528b2e8ea71d4c4b445b7859619fc15244ed95fa2bfc47c440b92d2237c3fb85b6859b102c16684ec81e703cc59a481d915e200647d877b12ad06ae59a840503551fae59a80f30f1113ae59b8789061e13aa3dfc99909cd1ea6572888289bf2a3c26f47a393a60f3a3cec34d09a91e0e28082728eeb2cb405380a31506173c5274435818e10d23b9c57515ba0ef238bc58f001104866768ceb024a048432f465d89ca136c2718b37165a213432e427d900209f459843279ebe2cf4109832713251c3e59e8b0104261d8a18cc31303490be63c88a4c82672cd418c82f881e710140994039807203ca18cc31908591ac629b8986818b031459c44f592f6) (q (ReplayFast.packedGroup 6 0xcde59b8b391396180410983368ddf257c51383488da72ce43b9885f0c6a259c0b787df035e1ff404e831d1656052412186ee87ff285c0f5438b8392262a0dac1330cfe058c59c88a513962cd459d883f07160b8c10a878d0f1e22c40da8baf069a0ffc36987731532217c31a86b702ea1bc231acb390c0210da1ffcbaf06a62cd459b820302a224720dac83f02c619fc09982e30f1a1e3c458821516762cd44e581b4866f2ce445287730e5210da0dac309166e2ce445287830ee61ca44c586b710be05d43b741639062058c02d8b3b0b1621bc596417f8cd60ffa0b1c2d51676162c113805b05622cd459c805702c6138c0d98037036a07ac19b816f02d20c1431a835102fe080a31ac58b10d5058e59d858b05aa2cd4113805b0562058c1a8835315fa18d41828249108918d62c5863482c720fc59d858b06122cdc36988ab05ba2cd412e88a31672229446a8bb511c227b44f7824f1316058c08b885f0ede1bec3dd825302ea0f72470c58b06122cdc16e8227167222944e584370ee5235657e858b0c6922ae59d858b04e5228e280834d07a51c664af87108cc717e43314133904a04ca336c16f0649067e0cf89188bf336d445045259d62276a286c9690d6111162928b2c87bb143422285f882fb2cb438c838d02fa132433683dd066a2ce416e8a54826719fc1a28132894b129448e472191ea242439047718ee20d5a43dc22b11a90fee76c83fb1db520ee5988dad07d63abc7308ec50dc61fe47688e6911c239f41d747a59cd21f62371cb311cc2224445588a11cd11b062f7893482672c0409943499abe002c2a4857d071e165c1df859d0fce2cc43ae8349130e2ce479f8891083e1e920feced91db619041fd83f303f908464af88a283f3257c4cf41cd87ee07ea0c1c7271335058e596860911d904ce0fc80570d8223cc14b813303063ac40b181cc83f32bf459e41e59d62398400588bd1ace207c2a4857d071e181c1df8f2d1ebe2cec7628d4b13c2257c6da88a11cd21f6476885f10b46056c4d841cd852e2cec271882b1bae2bf47af8e6109f62a641a98351167222943528d5f001622f46b3881f0a9215f41c78f8b1dda3b140e886e3166236b43ae81ed0bbe261c3b9860710be0efc0b781eb03e2056c2ce81cd0362142431941cd9a9627844af8db5114239a43ec8ed11dca1fec17f8661030b08a448e4163965a39846af800b0d8222f46b3881f0a9215f44158dd7071e2bf47c5882715ee2bec47981831d620a5c7768f5f16763b140e8805704e60b742808e750dc62cc43ae89870c0e22441df81cd11e210cc2d88e8b1e5a1dbc4ed818502c63b442d187e70cc21fec772877113a10736479829704e60b743718b3b09e613fc2808d5f0d82209c57e882b1bae2bdc57d81830266074459c88a5139619fc4648e751a9227845968e61001622f46b3881f0a923e2c7588f3f1dda3d7c7628b31039a2cec184887b06a60d441e28210839b3cb42ac8213116e1dcc42f86510d6e05bc04e86a902ea09c44af876f04f208fc20b8a7d03f207340f247718ee2078a371cb39114a2b943e98650886f2ce434484368aa303fc474417f967222944cd885f02fe2cc2183c5511016084c3b986e28393040407d84c883070a5c59c8827028319fc4d6829f159e18b441f88a509de23c42d8830d165a1dbc38f817b0f7a1464190814106e504ce59c867f107e2cd431689ad159e0a7c183883b085e1c740bd897912ea1ef40c18afb15ee2d2459a89ad0cfe2cec13982dd026629f427788f1039123ce58088f28d83335c3608cd491e72cdc219838115fa2cf433f84ef166a2cec1a98b3709b6080c4798151060923ce59b835106a62bf43f9424581ba0912331ceb11cd239f43ec85a50ea6198c354847e8fb31a7c45545a59d6216921eacb3b0a0209ca1d7ce6119ae2cac6a48b2d12d20f547448e8b0242155c1d7892700891f4e3ec87d310bd0a5e59d82968d8f2cec363429f81fe03ec14f47a58b56276c3d2424581f60912390ce8b1cea1c82474c0fb063d239e18e8460889b3d7c75888f51d163bb44b485a4875b0eb47af844c848b178c12243d793de0f5a46bc3d104a50ffe46b83fe90c3033c0588625040a27d4188809d10c1212e29088af1cc224bc42582ea83c3029405381e091c32cd4757848f1d72267246fcb311b5a0fac49b48d79dda1fea46ac3a713b523461f589c48f4b3b443d28a4a914736d4450c3eb0ff10be6768859f1dca1f9c3fd82f89037365c43b475790360712357c08f0d5d1b6e09281fa826f1b6c09b8b288b2b39a42ca429f907e0a7a26ec1a311461d5a0e3c2c302ae13740e346b593aa1ad2422c00f0bbe05222e5c9d50d65121673584848127172c59788cb114216345558aad04e60b7427c80931111172e26d858d165e2a6446589f911422ab454885cb0a3a05e4444481b90362112464c407134120de42b88368fab27ac13987d51675231e598892b05d117c659684e30be122a61ed88a90b3508b659b81a102a208b2460c9e10945023613c808c916b011425148ab93b61b44454c7f71cf91b6636c88530a4d227e1cf88aa91330adc15842bf966e1c7c5668a810aa10976068871f166e154c12e428d851a23546af848a83f302d435382bf0cbe07e2444c9cb0d6d21fe2ba856f0a390abe5948cbf055d21de4cf87f90a0a) (ReplayFast.packedGroup 6 0x4ec0ed86510c02137430486bb03d609da081c50100aa01ec5304025852e2ce446189cb114a009408181e504e5009614b8b391ebe22941c18afd1f161a940a78eed1d622cd466084d50a862ca402b8773077a15a42b68ec5004a2ce445289cb03b609ca012cb2b108e0b7c095896f1bae15142be827305ba1404279885f1cea06046af81ed03e229040ad895f052a261c43a8597077e16740d481650456276c7688ee50ff60bfc33081d9030a1b1c3a18025021d06a659c88a510be1f7c328414f96620a5c59c814f165a20f438f87970eea0cda0a7c6a504e6140446183831cea0b7459887851dda2cd414b8b39083e3cfc66084d51652272c57e88a500f22b944cd8f8b03ca180c6af816f0e4e1c945958cd7108e29043bf832d0dca04ac4b7895f0caa08446eb8545052a278c0e881a901c603742888987045606042c983db03ea0d246a583351e5a053a1a4c83d1506158a0a7c53b029e0c1219bcb311396229403c8ae5034619244b343359ebe1a946d58b311d62243c73587d90b4a07dc39a41db85ba076c21b430795ca192432842ef9512298a171c2d510f90a8e36584ba853f02c40678a0684c3001c14b425b965a352435488c0848b001c14b4235967a2b742cc42118c76068a101c40b1d7107ce6b3881e83d70b5417141e996622b9429641c59e7e2ce420f8ec5117a150c2a2857d071e165c1df859d0fce16ac2738295130e22444ed8ed11dca1fec3c88f471eae28e42438f531e8a3ccc0e28ee11d9a3ae44b48e7d1cd2357c50a418180ae05bc0f5417582ea06020f2c2dd0a0224520dac22700b6174a003c0070cfe0d120bfc22702c505966d682111661050639287ec822b0cec23284628203139c375895e81f705340a440e599aa03e459587050f6202a645e875d0e321a946a484e70e2101963ae86df130e08d2003c00715fa2cf2003cb01000e19fc4d6829f0c5a2ce441f89cb114a13bc44a80e511fa23c44658afb15ee0c244458b37159e03ec04a825300ca0f4405484390e9a1d2c3dd85190be61c7c59887bd10c205dc19240fb8cfe26b444a8309166e2ce40a0409596721714360892d0c02273428c40658cfe2ce441f86010c12096c122839d08420a8a003cb0102662cec0038b310f0a126c6d58eb10cfe3bb47308f3f16723b144e588a515ca1eec2968655022a357c005857f02ca069c36e810101f617b46b9865d19ae22f46b3881f0a8a22e42c880651676001c59c8b310f0a04cc572852d0caa1eec08a8165034e040407d865d114a272c3a288b1012a0b741394095882a17fc2664065965a352c4f0895f1b6a1e7c30383bf036a2cdc20f8afd1f16079404a8f2d1d62398402b82dd12121c8473a8ed1089a168c73e87e71cd205fc278806513a1025604a841483cb23f4465825b133506d62238433153210520b2c0e316722b940da8b2d09c6079459b86011136146c47e81650995079659c8ae5114a272c223843315321ada0dacb3915ca22944e5874507aa22c435b82dd04e504560038b3916621e140998ae50a5a20fc59d8b3510fa016c08a8103020203ec2f586c503ca20fc3dd8b3915ca22944e5825d11461db40da8b370f0e1804458827f122a282c27e81e683cb16a45964115907e04cc0038b310f0a2bf47c5887d00b63d7c59c8ae50a5a19544c78ec51676126c6d58eb11dda39841ab81a707aa39d40da8f2d1abe002c2bf81e516622cdc3dd8b390f0e22c4099878515ca14b402b811483cb2cb46a581e90d4a1cdc2a288b90b22165c1df859d0fce19843fd8ee51da2276c448879f1b6a257c4f087490b51045641f87850cfe2bdc57d887d00b62b9445289cb143a0ee44b386b7113a0fbc4c2809d05ba2a245a482db022a0cd433784110eee149a0dac8a509b610cc54c888882ff138c730872102fd06ce07c8a870519058e16a805b0561001e580816301c62cec59a8007036a0d4c57e8185166e0d442ef8b39114a272c41681b31676001c2718a98836717fc369416396722cec59a8007036a0d4c4678afd030a3e2c1a68d5f0d4a058c6eb88a50cfe04cc41f82e30f0a1e3c6d681e516762cd441f81630cfe04cc171878f0f0a001c0da8353119e2bf40c28b37069a0d442ef8b39114a272c44a88c9134e080c2ff89cb1672229448a84e300ae09cc3b983bd09fe217c31a89670d121adc333856902de05d406e85ef04c2158c595865314fa0b7c17781eb126606cc1d9854f03e507961018d4b03d217fc39b875d130e07942ba873883cb2ce459b88a513963bb431a86b70bde06ec66b81e48603017433682708407138c54c41b588c2001e5808d490e6e357c6b381330cfe058c5968f5f0a86375c59c88a513963b147588b3516763bb47308f3f00ae06d40038353069a2bf473a8f8b0406107c18080b1053a17b4432877b0bfe0b7c66b896f05ba019425289e10a8a274479686ee86032cec4e580e306a20d4c2ef8b35105a2ebc59c88a50da62a62101c353175e2cd459b820302a22472003c5e1166a20fc33f8b3b13962ce44528b2d04ba058c0da838b06122cdc79680e31a921cdc7af8dd71d8a3ac47768e6100ae13ec14783d31316138426c8e7509fe0cdc055878f0f76193c3fe83b11656335c1298afb15ee3e2c16f80f90bea0c041838ac9000e3b6c0fe896507fd001e1a487c5124a001c3458213116d))))) (q (q (q (ReplayFast.packedGroup 6 0x2bf459e8b2b10a6074439183091e5a07ac346897116623524660828d0e6e3cfc7af871f107a22944e58f8b083e398416e890d1316131c0cd82130229050e0f581fd028622944e58191119e1854139419195fa2cf441e871f03d607dc59881fd16561ff40c84143965619fc3c6878f11620a644128232822b3b1457b8afb1662272c73a8eed022a078c0a18209131e3ac403241919656081412182d5044e09cc59582050c0219fc45289cb05ba185448684491162182427b8723022a06444c581070359090e300827313961b5c595867f114a0b7430a890d089222c430484f70e4621f457b898b098e041c0cd819f035908ce3508342840b1d1c4668428833f248c0cf889a83fb07ac0fb8b310cfe352439b8f3f1ebe272c73a8afd1f162cf420f8e611dda07f459a8eaf159e18b44d6848f0a62142c44a897d09560c2479687c70f42197c6eb8ec500ca25bc6af8d6683fb2cc416f85c7166222944e58afd167a07f41e183050bbe05a4284877312ce027412182708223044426441fd967a156429741f7914a272c3dd87971162185413941f5862e17220f8c90d17f2244201bc04f006d07be26b84f309a107ae003803283cf182443e41db998229020eccb2b0dca335c520881283af22d445741cb924219a20e2c245006504066d5893680cf13546b380670a8204042fc41c3824211fa0d8c1a30c121caa0cec2f709f5065e39282d281bb1aa43bd80dc831b33b437b8cea830b164c0c083bf05f105d659b855502ea0d2a0c0ce75045603ea0bece6b1cfa1d4a0bacb370aaa125a0a7c9fd04d105266e1827d1b81008e0118021089d040e05780b1131d033e06680cf131d006e00c801b089d03ee4ed89fd0f4900ce0128afd1679009601282130065019e507828c80670a140198025042a17b42f78067165a0a5c59c8b3110ae1a343cb817c81bb129c0fd406780662f442f6829716722cec2718184806700941098032807b2cec4734033934a00cc594802516562cec2e38b35043e0c143f5403396620a4c019883d16562cec0128b290b8e0a5c59c87970bd2068c30480dd0e7e13ec1a88788806700cc59a8b2d106a2caa019c025137208cc73a8cd719822ca426a8847103e151445c86cf006608ac2a1857d05e6164c59d8b2d0d4a352c598849b1b562cac3728e61007e138c3b38297007a39a42818067167239f445481f50fe21c344b486b102b62bf46af859f1f1603ec4978eed1d763b4c7728f5f0ff60bfc33081d708aa3ac40e1827281f7155c4b088ae812b18f430e8a48810302d40578356804b009404080950102009459d84e308c22a640714095965a20f438f81c91676139427d8a9901c5020659c8296804b02040a480250bd203ec2f7888b17a2053c5988b29012a2cb441e85c50d82180430487130d0a0c841e381150d760b8a04acb3117a217bc34685e916762b3c01f84e3061a26fc54c83a315fa025449685c5114a1b042f9860110fe27342998573031a114c1be40fb965200940368e61029e335c59586e519821354423881f01f6352436480a90c0e36b42738db5165a1c7c41e814915fa3e2c04089a5114a123c59882df0bd239d47af829704e60b740ba86091abe040c2628eed0302375c02d87308303398444888a51d8a36b459888a11cd222a473e859d075e1ac47688ee50ff60bfc41d86610ee628343d7417596622b3c3c78625040a1a4c21c8311013a17cc18040fb829e272c5988b3b08c20c3420d840701f60d44594803f16560c743b285dc829f05242a38b2b0f0a052459d8081159e009459485e9029e2cb441e871f0f2e1dfc1498ae5114a272c3048a7b020617cc262873f09f629f4540889513462bec33787bd0f4224f443e81cb10a20c8a0a7c149052e2cec0fb84e315ca22944e584fb119e2a644cd87250d6d052659c8296825720dc59540818102053c59d812b1676138c2308a9901c504ae596883d0e3e072427284fb1532038e45285fe810300940a78081165a20f459d8b3516522bf44e588a502561d8c071814f02560522071cb2b0b8e0b7c3b981b1060a1e0c32881b704e605a40f3885f086e1f7c0c089ed020605d43bf88cf112a079435b819d032e094422289c101c6235a0d8cb350ab214ba0bacb3b165a1c7c41e84fb09ca040c39f84df01c617843a2817504a60f7442f41a99a920a345968e6109ce198a0a4cafd16762cd43b188a513961dcc0ed8272825702040a78b2d16621e5c0958b3115ca1e1445289cb0ca20a84139864905ba22c435b87d303d104ae59d828e81032cd459480251676138c040829703ee39d4352814f1d62398466084d5035204ac59d814f114a2f4414b8b3504e61dcc0ed412b9656335c42386e502560b7c03d896f1bae09cc2308a9909e613fc18e8eed0452052479686a515fa22943b98f8b077a217c2b4818103de07f40d881311a9607120d4cb3503522cec0fb84e3029e2f440c241a9906a2caa0c2cb3110ae2bec3c288a515ca192c4ca87a912fe064427d88cf0cca2bdc177417d8c962b9419e83470422196c472414f96720a5a081c0dd0bc60102012cb3b137200940c2814f166a0a5c02b8b2916560b7c596883d167222944e588c315061dcc081841b04e60b740f286b711b605f20c2c025165a1c7c41e8775052e2ce403c888b114a272c59a814f1506072402b868d0ee6) (q (ReplayFast.packedGroup 6 0x286c2c684331662192c42b8785139e136c14b8b3915f6064c1dd403d80ae009459b803d0bb1015e57e8b3c807b2c0401e404b89560cd4571843c807b0c0459d8b2b0b8e009459b830906a2177c21984db14360be445289cb15fa11cc0258d4904522a6413981ef007a1d9402b404b83ca272c59d8025166e0c04219841b1656171c18483510bbe2bf419681b51d8a1b9466b89ad198205046d689b91dda01b450d8e7505be0be44528f5f091e3cbc364810f015236d414983bf0b3a1f9c1b2867109420e642ba84651bae1d9479f897d0dc6012c3e3866b127e0bba02bc90b09fe026c02b83cb023a047c3a182fb05990bbe3fd85ab11660bba19ac9ab134612ac3f08ad508790cb6757841308ca0ef20dacb0103ca0be459d8025166e136c0da4301860200942ec8b3686473abc4ac41b5914a272c1ef8a1b15ca10cc20d893d127606d44448a9886032cec0128b3709b6079417c8b3113962c04219841b1602286c57288a513960f7c49e893b036a222454c42f996722c0414b42f78fb61f744b342e38aa60fb20c9caf716022a640c941e595fa07920f4c05101b907960128b37166a2cec17181e509b607d40f48b01167a2cd459b84db062e1d6c48e41e9939e2cf4598878510ae16342e18273052e0e0416e8b39119e229433484150bf607a43a887a883cb0b8c59a8b3d1676230c17b868d139e0f3c2c682f9114a079217cc70f16710bde59e8b310b1a0bd414b8b3885eb22942e542ef9eae0844155cb011ebe0aaa0f2c8dd03ca09ca171cb2b167a009459b8b3b166a0b8c26d83170b8e1d6c18242e3804a06ac59b42d38dd61b820a0c0f90dd60502155c2ab00110ad612d88ae855711ec10242779e5e2cdc13b86ad08f608140048395053f16bc13e83971e7d0a667998276852739d42cb89fd0c0d0a3e2e08f5485130bd42d6427d8f2216b213bc7911e9109a67698ee684c33b442d0425f8af615fa129c5430af9002e005857c84a315ec2be42459f1216ca121cf890aed08ce7c4848884233e2c2d942099f1615da102cf8b091107f657e8b3c83ef289459e41eb85ba133a0f1c0ab08bd078600d8288838b136c17b4019804200620dac83d053d06c63578b348353028c2e740a5814a1eca0cfc1e11651066e43e8b32832f1c6c0cb419988b62cda0c8c10f0a7d050e05982b4823721ec0c0410f851a139a044c0ad014a0de200cc0190586055c044814280972cac08d804b021d061633d81b08287084c2aa825e82830aac4b74041877e167a019c58b03690096580802500662cec02089cb1186229430a8272806700cc5808701167101e64d48882804b2bf459e8b01004900ce59d8a1b008226e459a88c313962bf45808b3b0286010446189cb16022f84596883d0e3e1dd43c2818515ca1e5c03c88a5068a08440d1803310aa1924489847511b20cb44138140830b2ce4580829682872cc40a188a5038a185413941438e1e2ce2020cb3b00822bf459e40418b1a010414b8b38804b0984012404195fa2cf42c680410a0209ca09bca99121501060208b2d09c622944e58b01038a0c344858a9880832bf459e858d0081049608186408083010414b41158d52212a020c04103d622944e5830d0c2a09ca032cb2b0d1a05c2020c1eb114a272c020878d0f1e22c430a8272808307ac45289cb030a22944e5819115fa2cf446783091e5a352439b814319820a342a281150dca010466b84e7052a3cfc7af8f8b083e39840c78eed024a2bf459e814319820454372804119ae171c730818f0f422bf4467830909f601947588f2d1196352439b828d0a8a139c14a8f3f1ebe39d47c5841f1cc23bb46eb89870c0e0efc09b86091abe06a46d68ae50c92194209bcd490e6e0a342a284e7052a375c4c38afd119e0c247968f5f107a39d47c5841f1dda21f46af81a91b5a2b943ed8650824b2cd4757848f024a36b46da81370f42375a0c8cb3115ca1e5c458864912cd061630a8272826f261c4508ec5030904963cb86e880cb1c7c4e58b3d159e0bdc4a184650e7101060f588a513960104466861504e501060f588a5139607dc08a804115fa1e8459e404183d6078c34680410c0218bc323806515fa229409b40659662215c4da4041914a272c0fe8afd119e0c2479688cb1a92050c660883d1bae2bec39b828d1e7e3d7c38f8e751f16107c7308eed09f6105c0928eb1032221f4263810700ca23bc4658125082e20f457d871f13962bf459e887d0e7e131c083885315ee01040cd819f0bca16d440585a70332084c2328a4680cb215c4298af70ee23a2c762806483fb1acc59841f7966a07dc30a827283ef203c30085e9119e10cc09284fa83c722944e5861504e5064657e88cb114a182409bcb3d04261dcc09d4125882e1c7c41e88a5159e203c49a886d0986182427b8a2d09ea1f2208ac1150f1e1e3445881eb114a272c30a8272822b04544e588a503d6233c30a8272822b07ac45289cb022a233430a8272822b07ac595868d12e22cc457e8b3d0ce22bf41848f2d1a92050c660828d0e6e15140f58b2b0d1a25c410e8dad1662335479f8f5f139639d47c5841f1cc2063c7768dd7130e357c30381150c72203c3238eb108560efc0d48ceb024a04dc373865f1d8a19040324115965607ac08a844905ba09ca08ac6011bae20f438f8609034621f427b814304e6) (ReplayFast.packedGroup 6 0x11cc23a86ab0f8a0edc14087f8839b0efc51487a51db23b6c02881cd02c9132e2428202803f36b45988cbf03262ca40b2801f00cd131e594867314550a562478294838732fc0be81c312b1107620e80b504ed05f673a817c898b20345338506883b3abc59a8733083a09de73a827689770e5c79f86a28007008c0678002894f14344fe840a894b3ac44ac449d8ff60bfc2d5821108061c5a24dc6a3092d121e7a98486882b3b1423d44039166122410240df81be105435142c588060b142af419389aa064c59741f3965e22f40f944979eb22822243cf59090d090e7ab824284133d5c10444899eae282223fcf351e8911f6735869e84233d7c10842459ebe09121edcf5f0ae109861ed826088f7166c13043bf877e098223ac3db0b3911ce2cd859c852b166c2cf410f821e0a5222fc95f0529102e20586b088ab102c75d441192d23aea08fc11f16550ebe10683ae87a30f44599436388aa104219ac363167107be0f78b2a80570cd40154417882e2ce20f1cadd139106a64098b2e815b02b40f140a7814e06a222dc017108911560a086ec832305046af85410dda0644597445385e60a4a226c987037e0a4a0c8c99f0dd6064221ac3c5086910ae2158b2888932cd459489ad0cfe0414475444791620be217dc2fb16690a1e59a8acf050d10b633d8996833f2ca459a862d085a067c42741859162061215fccbf1a92122c6d68d97057d045673a8114888b2ce41a18b3b087f2cbc27c827288732ac43ca87930232220413f4115822a053a215c5cd0c4d05060a08b2e806f032401b4429967613e41394375965221342eb89b306e9105e57283b086c7018c1b1428385061fe200fc01f0d52123220ac0510e650d9e59e89eb06cd0e2e6af8b2f16522cac382838a8823206c35282f087ff001c30a4235967a0e6c197823483d319ac0f4847e87832cf456e89eb157a0f021fac621063d0c46426871f06210f8e33986c30b6d0f7659e8abf08f90d2e1a58b2a87ab1ccc52883b8822f045c43f43d185b60a921e7c10306ad0f2e13487fa86eb2ca43108374878f1be459643bb85563cb21dcc5bd14f109a64dd826882ff0adc0bf43b380b618321d8cb3914be1cb21d7c2b700b60fd21d1cb2b139e18da1cfc725165e23e4598436f8a022cba0aec70b02b90cf66cb8d491b5614845988b2d103a234a18ccb3301960dba169c2c71082160202ccb3702ae155402c83191295091e1698247167a16345948673166e091c21984ef073a2cd2169cb29165e091c5958b3d166e0b4c19e8b350b1a0e7215fc8af0152001415f439d966e0c5c59e8b3b0612136c1a983510eb607da19ecb0108660be2169cb3d166e2cec599833d0b1610cc33a80c705a60e562778b34871732fc66a83011025091e1238b2f166e2cec27c84db06861342167c2cf16650df659980cb0d99091e1be8b371652091c4d68b3b068629942fe4247848e0df417a8b38848f2cc4594837d0ce6274c5978afd166e2cd459d873b16660b540a88b35062e15841a184ed0ffe10cc1548247119201241f1437d95fa0df21c3c151042e14221bec37d16562cbc5948b3706861b3433a843309dd0df65958b2f166a0d0c59d8b330d9a031c16940a99b2e2cc46d683eb01510b4e59b82d286f31a6459d42bf9a9232fc594825b057d02a605488ae86971b5428942f19b2e35241468d9f165a064417887f90e16365c43b87f902bb057406e4125803604921a1c80914d1049e6cb8cd701f2367c6da8b2b197e0d0c3fc8505000a0a4409385208693162c3ce434381f2367c65f8b291b6a1fe42828149057d0cf6599858b0d990c6618c8b3702aa12740cc433796760d34184433589b60d34189839f070d0cb6599820d05ae077a180ccbf10922ca217dc8ff034d0be633f84ee81f739d44c3889101f6276c3fc81490e190bbe3cf885d0af105f60be8eb885d7188c34342d38e7605443ff418d824e0634320410d821a0c7a0a7ce75029e0baa166c27d0b5e107c7a042bf88f21482155c3970fc90a8e59982b7054d09de399881900a216e42dd42299162222210ec5490439082e119871683e302940d141ef93a619cc47b41e596761364522403d95ca00f20dac0450dc1047e52d8a59023e082a0c9c2d30519047e31f82a282231b844e240a989461b6c4094025804a006459d811116620bd4054411d857e2d22088cb33044e21c2054c01916662cec2c582971671026e00f844e80db3b6421f8eda80af2cec2c58296809700cc0f8403d914a272c53d403382120442012c01916662cec3d08b2a8033224c0128b370bb22c040128b37167610cc0f2803d00ae286c73a89cf0d1a123c797806d09b6026c4528d5f1dda2bf44dc84ef11063d7c1848e6119820d441a984d50bbe0cb4762892d0a8e012c05486e11a921d7434c803315323cfc6eb8415130e0f341498891077e16743f385ab04220aac7ab88b30ff619ac4ed80190cbd02a60128b37167610cc0f2803d0d1a13bc6608a1b0136357c245828d139e015c57e888306120d4c1a885df065a13544dc8e611ebe3bb40368e75091e3cbc762892d0a8e012c6d6875d0e32257c1498db5077e16743f3867107d60e646eb87f91e7e1b8c734866b1cfa1fec13b88b31e6616bc39982111d9a0aac75c8f5712d2040c1e6409b804a2cdc59d803d00ae2ce457e839880af))) (q (ReplayFast.packedGroup 6 0xa2217ecb3116662cbc08b829684f72bf459e41c396520a5c003418596760c241a883530bbe11144528b290ec60ffc139411796521eec2228b2d0f2e22c44e588a51676001c30a827281372b943cb86430a46061200fcd49197e1354146854504a639841c78cd709ae28a46af848b1cea36b400f86f50d5619ac13d8ecd0386026c4ac40339bae32fc26a8d49051a15141298b33166e029c730838f088a2bf420f8f2d1d62357c2458b2f16522cb42bd89cb1cea084c3b18ec51e7e001c01980b5015e0dd41ab88571b5a1d742a88987039a224437a866b05da16ac1088009040a12244598eed0ff500ce5978b3316522cec2228b3715fa084c3b18007165a09742bd88a500661dcc1de827305ba045a019c4450af62bec5948b2d109a297c52c8a5d14b617cc2e8831f00660ea43da8a81134e185c20686d882672cbc5998133167610cc4e58445114a2ca413987b907fd04ce65f84d51a920a342a2825319aa2ca45958705021e15ec6eb898708a62ccc59781331d62357c5968e75088a2cdc796841f15fa029c0858e61166236b403385950f4a1aac20a82130ec63b1479f80cf04d23b3417e827b00a2037440840cf8af639d43558d49165a25642b98023019e01144a642fd85da09ec2d580510422197c00482fd080508263b1846a835b22cc1044133819a02bc05a8b290cfe0e8c0998b291656273c0d643c793b625642ab40a7965a2ca41e38745014d15f659d8a1b06922cca1bac0cd016a2ca422089de814f2cb42228375014d042e59589cf02160a5a254c959095115ee1a18b3b069a1594597455f9e7e157a265cb371e5a1a9c2bd42cd9e5a2cdc73a81810cd61fec35589591d9a1ccc14c82cd0422132c00444bb891212ec24b4577804a2ccc00c8b2e8aaf1054134857c81bf155c76687fb116616bc1088009040a122406f8496892328a4144427b85da09ea243c4910a69082610486a3090e15da20dc0251666006459742898f4a1aac33589590ff63b3414442038cd61fec7a0820311663d3c20d457996723d041cb857a88370b3420d421d84ca36b45988e61043a196422682830af10a2639982888af30104335857c89530bb4766827b8b5620842bc42039e822ce433587fb116616bc1088009040a122424b8f510d4e1a8c254827a8103398410182691d9a1fec17f85ab04220204004428985fe2644144841a8afb1f9c3fd857b8b5615e6459841b842215e21edc9cb08350eb61ed83ad001115e62448577840a00261a18008870b2b941c243ef92ba0e9e1d38958870b2cac34683ee82bf057c1c243cf8cd60f3c2084563806a0e222afc8910d563b142868411082a158a012c025165d141659e8b3b0b160e0213bca2913ca11aa040c20509122644399808104ed132e1028489092e107c7a086a283932cec28684110391127659e858b0572086c1534227967a089c3b1446b96762ce479f841f09390f2e24284cb082a0f2a1fcc84d08d5029e05383f887970f2c2af40038a1a000c205412f825e02da083c607020d11ce239850d0a0915ce4ac8003099515c64c48cc08ac71fec2afcb3b0fce082a2abc48f12010cbe031832e804b2cec0128b390b1e10a205ec485081500960128b3b0032163c1068868804b02f45958b310c96009459e8adf0ca10d9e1b38b3c817b02f416d801906860aa2088cd490e6e2cb433584111db23b6c02886ab131a037408841b59a921cdc596818113b61fe401180cf036a19621b3cabf06cd154e2ea8444875f08341d7852e89930adc3d181de866b105419a43f59676136c27d43358fce25641e5820a82e32cec222809300c60d0419a410b9652001c0b8410794521e942824033965221344e58445114a1744083803309921d14489810b07ea22c22a8c5970c0e008c06780450e31153e73a817d12ba09a40e4c4150939012e0e4804a8a93111459e8add165225b43dd832e8a87107c105453f888a2cf421cc063158610e41b34235966a2cf42228b290902018c4658119046914ee38f8acf167611144438531838a13ea297cb33056e1602105c8b304fa082a296c3dd166d149e73a822b099d146659d834d0a31146e79f85028a33163c2b241d78046033c26f81d68a27256426f88ae803f335c6af8cbf1a92122c596801f165d116659e85e9100d10ae51a82ad049a1162121cb29135a10aa105c4890486082a141c9870505144600b87fe8a1726442d78245001208cc284c489092e0eec351441d9d5e05f4766841c851f3d4c1dd828e89871fe440084ec881f115408a84df125d0ec659b84c30762069a07fcb29108219fc4d685d1081e070407f818486c32ca442085d106c2103c304450785aa077c02d886e8a0b19ac24e450391661222141c181050603ea18fcb290ba20c7a27ecb3b088a024c08c43bb87763cba005c00b09ef064c2a444f18c9a0fec3f7431f8daa0c7a13dc70d04f513b60fc84e79142191428244df8046006c14844a594f61a0217ecec505f910463358269091e129217ec41104d23b3417e44dd817e16ec47d877b0c8216fa20eceaf08390a9633f86211491019e6d68067166104362a8890d02120432117cb33045e031c15244d9997e357c0c98b290322254c0fc442b8cfa10aa26bce75197e135414685450526165c4c38121021d133e73a847308ea13364fe86aa894f39d44ae84a68503) (q (ReplayFast.packedGroup 6 0x1022000c00100062cba000c34300021114597806d00022cec597857b088a2ca4003809300c613f402482b7012a086c25b83390dfe07445958b3103a60e6c1a0404995fa2cca003cb2f00022cec2228b29000e0adc10d8095096e0ce437f81d116562cc43258ae50a521c941a381ee800f2ccc0038b3116521eec0008b3b165e138c2bd8445137e070c0338b370092272c5998b2f03862cec22288a50c2a09ca036c27b16660adc47c8b3100da14b204ac21b0002016c0bf889916620b6c0854067939611144528433026d001e2228b2f16662ca459d82130ec6001c00089cb114a09cc30a830c80bb040c38684370aea108a024c8cf116207ac0c140018002000c597401f9652223a001cb290cfe19cc595867506861b32000c34300ba2cec00f8b2f1652272c001800109b601b402489ad112a13ea024ceb1003e00042b083171676136c0018b3d088a01746ec8b2f1abe229459488f905aa083425088730492092c0338b3b09b6111459e806313960d9c08c88cb040223243ac84fb00920c72033cf2f0856115c59583b51dda398435a8b2916561c1466a84291e7e32fc6a484d5051a15141298b2d0af639d459d84451b5a1d744c3845300ce08ac0c086ab019e105413487e70ff6082c2858f51077229ac53684ad095e011438687e880db111459d8b3d15ba2ca459883dd0f761e2c19783310f6e01b459d8219042e0c741fa406d80da092439d406d8b020ab4595864b0a5500062bd844500062cf40318add00ba376465f8d491abe122c597801f09aa0a342a28253165a272c4528e75166e3cb420f836707ba10e44f5821502322cc43ae80ad1196000430788f905aa261c73088c9049608fc126845307c21a24328843d07fa3bb4511809d0cbe0594185855e8007017400f89cb1652000c21988c900da26b444a838080db11142bd8b3b165e136c54c81e308660c5c10d89cb114a179c444806d165e260c3ff406d96621acc3928b2b05b610ac14b885e80072cbc5948b2d109a025431689ad020a000c2228b37159e090c5948ae50f7600f430082970761000e598801f00ba2cbc4e58095165226b444a862d165a2134082862b1cc20ca46af8003088a22944bd813f06e5000e5968b370a7615ec73a8dd9197e13546a4828d0eba261c448854504a60e3c24585511b5a2cec47c824908b6086c35c848f04ba11142f98a2302ca000c4f5886d09f5000e2bd8e750d563cb459b821b1bb201b4762894d1dda133c001866b04110266431887f0c09025604c809b0132007c5978b3b166e086c596825d00ba32fc6a48d5f051a15ec2228b290d7223e4124845b014e025455f806309fa0fe2053c21b0d7223e4124845b1dda2ca405a80cd08f202bc1ab82971d623cb459b8dd9197e13542a282530af639d4222875d130e3b145378453145201b42358cd50cd6019c08d409b9662111457289cb114a1a2204cc01f165e0a5c59b805d0af62ca404c801f165e0a5c10d805d1abe15ec59486b911f2092422d809b0f7602540b882dd04e5026e10d88f91dda08fc16a82971d622cdc4e58445013627ac1c9809d04e205bc13982dd0461026e47c824908b6086c35c82971bb201b47628cbf09aa3524146854504a61d742bd898708a636b479f8445166e107c7968b2d1cea2cec5948b2b19aa1c14033818104560efc2a781e908d5026659887bb013205c416e827281332cc410d89cb088a229404c8249088a2b9459d82970ab2086c13988050d660b741e18b2b10be0f443b580ca81332cc4222858105ea2caa04ac44500da0bd4595406d8192225a02ec34304f62cec597857b139611144528b2900ba136c2198a9912160a5c003405d803e2cbc5968095165e2cdc14b809b003e086c02d8b3b165e272c5948b2d088a2cdc14b8007041e0ac411f825d022e01b44d689e9159e225402e846509f6250c0e2406d8af639d465f8d49051a2cb459b80a71cc213543ae8d5f0916151412985910aa23ac400f8afd1d8a086c02d8b2f13962ca414b8007041e0ac411f824b05760acc796806d119e0794776805d0ad215b40988b4709e228a4235866b13b62244072871901ba048c04c849281372cc408b4095812a2ca459b8297000e026c2228b370436016c4e58b29052e001c10782b1047e2294036805d0aea1a2204dc44501362ca202ec8cd1196222c2228b2904de01740b7809d07ae0a940d1406d9676272c5948445052e001c452861504e500ce4c783570511007e1a18b2d165e2ccc594884d139611144528b3b04f6097400f862d048626b419489b7112a0c2459b8acf0a7617a44fa888b16620c443de8213028e061c2f981a702f605dc26283d7085a027402e8465064a250c4ba8a8b1512047200fcb2f1666007c57e839d139610cc57e81851662045c14b401f966e0bf45998b37014e39842228afd083e3cb40998eb1165e375c65f84d51a920a342a28b2d0af639d4594803319ae084c3b18ec51e7e001c03680b5015e06e4066809506ae11e408789871122026c00f406d965e2ccc5948b3b088a2cdc57e82130ec6001c79f8ec5026635242bd8dd7197e1354146854504a6029c730838f0066335c26b841f1d62357c2458b2d1396229473a8773077a22dc776856d0ca210f404e827305ba18540c5885f119e288c0b787df09f6117c0b2871905a2138403681cd0262) (ReplayFast.packedGroup 6 0xbc0188297133500c618387250e4e08a2017c2dd04e5007e59d858b01022cbc10d8b3101ba2ca41f1801f05b6111445289cb005e233c18e84ef08b605a459a823904e21dcc3bc402f81022cc400f8b3b0b160ebc597804b05b603243668105009e00c40178b2900862cbc2c58b2d088a0c2479682971d8a39d40008d97197e135407e84e916620fac6d68d49051a19643cf821b07c60d14730889104a6114c06e82b305760b1c45289cb1dda22dc4c5872904e613ec27f868b06ee0dc409881070ab21dcc21e89670d12217c1f9809d02de0db41c6827105d2222411d800511960f8407f81a6820b02045978b3b0b16007c59883af088a0c2479681e5052e3b1473a80011b2e32fc26a80fd09d20fac6d68d49051a19643cf8b2904360f8c1a28e611122012c129845301ba0acc15d82db114a272c77688b70e5209cc08284ff137a04c4094852119ae041c3b9863312ce04ec0db86bd0515041e59a8eaf091e09da064c0811676162c5978b2904360f8c1a28e61009632fc26a80011b2e03f412984e916620fac6d6801f075e352414686590f3e114c06e82b305760b6c22288a5139639d4064805b1bb21ca43fc81050ade1cbc11e8532820b3b1420f8eed1e7e04142ba877304da108c59a8eaf089e123c24841059e7e1aac59888b71d8a2244776896710be0274231816f0ada09c4098823d0472143425e85db04c20c1459a8eaf091e0a22025cb3b0b160204597821b16620374163801f075e2cb459483e3088a22944e589eb00c62b7414b827305ba145c28e81790726222421b88cf0b62012c2e8810d06da284c089827e81032cec00f87a1165d007e59780810436007c59589d31676162c0718b3101f60414072864b096904162f68ab30b16086c4e980e3166203ec5708b310c96057a07dc1d110ae1e9a049cb3b01260202072c2cb0d1a1c1a071c2b9076621a2049cb2b165e2ce415c821b0b16037417a8b308103007c59589d31676162c5948445165e024c4f588a500c62b7410d829704e60b7442f83e90a3a05e4220843704e60b744528b2b0ce6274c2f6834b01c624342598b3108c2042432380dd03460b1c1b64061888a2b7445289eb10be0fa428e81790be6131c0a28a428067086c2228add114a27ac5958b290ce6274c57e89ad090213d457c8af501f612dc1568b2d058e245c31480af05c9007e019841f165e086c59d801f1d5e2cd4595858b00c237640408e6101ca21a42a38b3081f7074416a820f053a2cc447e817281cb335445e80191b2e03f4129838f1656162c7768b29197e1c14247848102820a5c219830d0a6e3cfc79682f1130e3b14083408184362cd4595858b1186112c24087071651018659d8b2b003e2cd459780610d1a00cc2c5827305ba02045978b3b0b162cac02d8033057218342a38b3081032ca424089ad15f62334219830d0b62208c4178af7165a18a417588b10c020582030c58b052d00ce5978b3b1672162c14b401f965e2cec2c58297003e2cc459582f51671007e019855904362cac59d858b0dfe0b541138b3900c200646cb8cd5117a03f46af81f30a6e00cc6ec89871cea086c59d858b10d20c045958b290e0a32fc1b1822b1d8a089c59c85071a922cb400f83eb089a3bb400784251e5a0bd41a28dad057e398408a895d094e115423d826908d5018625e83050446093c03082390ca20bd44714033905620bc595868d0436274c59d858b01ca3b14415882f10622cac4e9805b0d1a357c00c8d9719aa22f407e81f30a6e094c10d8b3b0b1639d477683eb0c1a141c11382b9165a352459c8f3f165232fc18084d900da107c17a870513120a7431b84531b5a39841c58891137a1aac01988a5083e3b1459589d31dda233c2828f2d03923a2c4c788ef11e2073c42d828a80670be475880cf077e020401986a906650396598864b0f5a247a06ec1630dfd033e3d289db09be26f2066cf3f1e8228bc3e1845081972cdc50f836f0e79019e59b806702aa0662057c8cf05ba23bc37e8878800f02bc00340bd817a0f2a056c9db0da21fdc26640a78a6e113200cc0190001026e4c38e75112203ec4ed87c103f102561a18afd105101be10b825480db365c3cf815d05dd01ae2d7892f115a0122034c55502a5019e034806a809311fc24b828f0759006601280191665002e1208760800f2cd459489ad048e02d406682fa80072cc41098247088a17cc0d3853d013100060008003165d00060008b35165226b44e58b3b088a22540038b3d0a7e2b74031850f15860d0c57e8b370a922ccc26d8b31165e120c52982d5046a10ac59540079396000459a8b29135a163444a806d165e163414b89cb00022cd459489ad0b1a2254230800700022cd4594862d135a10bc4bb897b1abe272c2c68895088a32fc5968d49109a288c121848b020a17cc19080670af639d459480010c6239846ec8cbf1abe13dc0c9845f130e224400584531e7e2cbc599821b059e2cd45678445083e123c75788f905aa0aec11f824d0092120c3008589116e1eec77681311d8a05944ed82610511019e59887bb00cd01b61848b3680cf180420b4049888a229459d84170c3607ac04c400780022cd4594862d135a10bc5678287046e2cbc4e5858d112a1114452883f08921c7452f80070486067c3de817707ae10b414b89650a3e1ca2003cb2d00de)))) (q (q (ReplayFast.packedGroup 6 0x56c02d82131e7e0f6c46783091e5a2294247800700fa375c306810b003e0b54057886310fe02640b78267047a011c0a240b9965226b459d804907b6233c230405b965226b41ed88cf1676012423089b91cc22ca44d68b3b0092269473a805b1bae000465f808700da261c448818b071e181c59883eb1b5a3cfc1ed88cf06123cb47768d97030a123c5968d49051a19643fc8ec5099e1f9c2d58009091222cc3fd866b03a6129c0eb8d5f0915021e59489ad07b6233c59d8049048e11142c1846106d222c203ecb31197e01b477681851d5e0a0c02087e70b56002424488b30ff63b1433540498b162c045994039844201f405c80870ab2012401c41e58b5607920f4c7f902c50796281800883ab196426141d38a1a1aac50d8e74839f276c0b0833481331e6c04c8b30839b11143148246820b2cec082415b965a0d8412340438022005c021404b8026012c59940098012056c12241c986861342057c0af166d071659d802d08e5070e599802d093902a600c80a880cf019c12340f381e62cea06ec20d01b9038e10680e2819b0d8c597406f819a2cda012c02500dd06e600a8510824f000409341b1842600b445b41ad843600b44024183874e05f20bcc3ef02f905de595864b02ee22944ea834b094901c603881788013060c00441a780c205e20cfcd5f165e00643af41999abe2cbc00c8d9704c900960128000832b106c000418b830e32fc26a8252830f00046cb8cbf09aa03f20c2c445083e091a0c1c233005a08120bdc02d0d3903160628b3c81a3034459e4179805a06b2005c02d001505de5708b3c82eb00b42654173805a080a06fc02d01bd05c6016857882cb00b41664163805a0a220b0c02d078d057e016821c82bb154c59e415b805a08420abc02d0731055601681f682a700b43b14147805a0c9a0a2c02d06b104fe016870e8113022459e413d805a0af2031c063167904de01683bc82672bf459e412b805a1fca094c02d0a95048e016867682330b9459e4117805a247208ac02d0c65043e0168738820700b41b240ed805a14ca074c9eb167903265f78b3c817f2be459e409395ea2cf203ac73701fa13a429b82f50f7d01c64ac806080db13542748b2f01fa00646cb402d805a2cea030cec5091e253a02ac2e704aa0682019c0e901d900b60198b2b005a2cc43258ae10ca22cbc2c68297167100ce597858d006614041a683d2809301c41f3403380662bf45994033965e1e8416d8054805b00b457e8b32805b018401680491652086c2c682cb0cfe1ae4597402d805a15f4597402d80662cd40248247157a045c59c89eb00c20d34594802d1656001c10d82d70b1a13245968add05a62bf457a8af90192184418c84fb09ca1a4428a4061805a2cac16b804900ab16341238afd003e08ba024c02d16562bf419f4033805a2cac2c684350066007c12384b080672cbc1a6858d0ac900b608b858d02462cbc01682d5048e043c28c88cf15fa007c1c0822f006500b659a81230436163459785071a922cb416a8d5f022e0fac02a8afd1bb221cc28c8b290e0a04746cb8cbf0006335403a8193091607e426a80fd0a6e01b4469847d04a60bcc2c98ec516722b741238eed04363cfc73a8093094e0bd41da843d12ba00b423d8dad1cc2081c08a845504d23b343fd83d505fe26440248119017e3ac42098e8b0206043c477806080ab048c1238435003e0154597858d0e05048e15c858d0246183459741238436016c4388b2e823b15dc0004117822e2cba035ceaf1cea10744c8806a823316ec2df84dd0036056a08bc58d052d044e59b84db02e9043e2408b28821b352439b86591abe1b82084ca890f01019657288a513962cac09580650bde1ea4325885706421f2c34d408587b225f404288a7143900c64cd8ae50061002e59e8b310426002c29941078046006c463404f891e3b1439b80191b2e03f412984e9130e114c5148b3107d636b473a8b3d1656335432380f9118a19640ff87f9050604c402740ff8f9e1f444b340498b5e0122068c0d102ae1a52079cf2d166e2ce479f85428007000c59d4043966a0c14079400380062cb43528b2e80072cbc07f8b310006086c59e8ae10432085c18e82150686272c0848af515f22cac241864b09820f4c5978d711ae61ddc3be82dd09f21afc51d839112e606545114003965e03fc59886a900060ae41a189cb0212010c595864b01f6043c5978d710006043402d8106821f2cf4570836a821b000c1a18b2f01fe2cc4354810905720a9c14b8385167103fe00182b9068603fa084c0030f42025604a8b3c80070d0c59d8b2f000614041a683d2818b2cd455e881680072cec59783431ae209cc27c81d506862cec0848b2d165e111401788a51652091c0858d711ae61ddc3be877b1396000c56e8afd15ea2be417282a90c2e0e942f98421130225cc09e82cb0fad000e1a18b3b02122cb45978445005e2294594824702161aa43bd88fb167a007c0068013002a07dc00380c50005042e1a187d513da27bc1398b3d0a02007c0068013002a06bc33c81f711620e52084c6a5165d01c603881b0820f086c2c587a703aa09ca060c0c1003d0416280858b07a503fe10680dc8193005c00a834306aa2cba040c34308c1013e33586ab0951012e00680150861010e1658833054d007e222801f15ca2cec59788a50b16) (q (ReplayFast.packedGroup 6 0x2cdc59c841f0bd23cfc7968d49091e3b140ca80070b0a084c0d8813b1bae272c43883eb1b2e39d46d6800b118a119404e84ab05a2043409887f90502074c016403180622ce2016c7e70cd61fec099400b826e002c7578b2b03e200b4027413b8b16038a088c7fb05da04ca083cf2d1cea06546cb8d490e6e03f4274898711220fac6d6825f08a63ac45978d5f05be171c0da81a1017205a40a587e7020e04cc08887fa80db3cb40ca8cc100da261c1c18f3f1b2e39d414680b50456060413081610fce257409987fb0cd63b6476d805107ee07ec46f8d5f091504ce79f8b39166e3cb420f81e480a7084c368850d1d5e008c00d8052825f1fec4ac85ab034d043e35589591d9a1ccc238899102c616bc1dd849b0011042e2868410820311d4130848f0a49034673a84a712ba1042065c7fb018b3cbc59b8b391e820e5c0f240b99d623b141df40b5966236b446840ab8cb202aa059cd49165a0a3424581d4815f365c14884270201009615c802480732cd41e4830500720682055c7f9137a375c00184a2814725e456c896a81332cb4161814d0ecd02260fa8304810f1504054406f9dda3b142478005031e181c293866b0ff611c473a86ab1662021c00c8eed1d8a123c002818f0c0e149c2388b31028e06c41098585139639d4452806f0aaa078c0ab8425020610f43448f3f0106011c2b6897d00fa058c3e283b704b1021e59c8157166e3cb40b9407d88d2126412c8279025d01be5988213166e3cb40b2841f0f8a0edc011801b04fa0b8421380090e5e146a031c0191b2e352439b80fd004e00ac29b40418032365c6a4873701fa0a4c0538987004e00ae6a48b2d000a0a3407c8cc119ae335409982f90b06210442b87a111961f8c0f340278032365c03684e9198203f417c8737061a3522009c013166e009c0d78b2f09420d0c2124027860e2cc2009c6930156028c452871b1676004c0138041004e047434981af1b2e02c405a83cd029206ec4528005091e25f41a181e302ae04ec76283071e7e2cac66b8dad0dca1f1c45e865f01fa13a41848895082626e4730818f167604746cb8407135a00ac6608e75003e05042cb8eed1bae1964514898703d10106232858d0205004e59887cb00b61eac49e8941128a004a013cb3b091e018c03e858d060e06bc59d80050d262cbc05880b5079a1c6c7968d5f143626e43d08dd7004e047410981371d5e39840c78e7512fa1f1c32f85971dda0b7c0cc8d970d5205242478dad0082084c452809d118a3b144b38103026e3abc7768f2d091e00144dc8e61031e2cec50d8e75016a25f43e3865f0b2e28a43f387a11bae1c6c0d7819909d2261c448806f167600142e384e50b1a13ec1a8831d0bee05a4005406f93b601bc33587fb02e90106274816d04ce261c79f816911220c744ed84611d8a010408681e880fb2cac66a8b2f0c8e286c4dc8d5f03e60c1c2c68213016202d41e681af003e375c7768f2d023a365c76288c5026e3abc0af8f3f0f71018e796811d04262cec6cb86a9016202d41e688a5000a123c232805b06860cec04e86471656335c45e8b2f1abe3b1437085c70f42286c0b6810f1dda26e46eb8f3f1d5e057a02dcae513e1009e59d8eed023a365c452848f0aea11942b7813b1d8a0c1c79f8cd703e6057c75784131286251c009c58d112a14c2002c005048e111400383430d0608541e08b331652009c2e8805b05a6018c22c8b3105ae16dc2ad86230025016e5948005004e174405980b1048e111400383430d0608541e08b2b0bda1b5402d8675088621640e0405b804e2cac2f68445048e001c1e08683042a0d0c594837b165d009e4e580270642111400388a502b9004e0098005048e111400383430d0608541e0832b01d2229459d8b2900c617a44d68093017e068c38a816700b60224597405b855a0b1c0e6886d0c32295a013c247088a001c1a18683042a0cac1e080e9114a2ca452f80270cea016c392853880b7295c017402796761114123800701d2001438d8a5f10da0d0c27d80139652233c2774005848e111400383430d0608541e08b33065603a44528b3b16522cb427182b70546077c297867503a22cac4ea84f5053a17cc002839f14ae004c30c4005848e1114003834316760f04341821500022cb429781df03a22ca415186751656275414e88a5065613d459982b709c6200c36e8177000a221c0628b3101a2009a009c8cf09dd001e59d8b29009226b40038013165a0ce45958a650de5004e597807d000e2ccc59789cb16522cec024821b07c6015c79f89ad112a0c247968dd9030e00046cb8cbf1abe064c0df88391cc214dc4c38607048e016c0018eed030a123c73a801f1122004c00a837d16560c0421d81f909ce263c3558ec5038901f64e58b29167601240038b3304360f8c4d688950ac9016e0038b3304362ca44d68247088a17a44e58b3b009202c405a8b2f07c6153444a88cd02160c2402b80af01962734442801e800f2cbc59489ad07b6233c59d804907ca2ca44d68b3b00920f6c46783090cfe091c22285e9139622940438b3101722cb40ad800700b615d42328689102a250c4a3871b0339016e1098136800f26e4730818b000232fc59489ad167601244d2808700da164459883eb1b5a365c05c8d49051a19643cf8607165a19fc57b8afb1082073412384450bd2) (ReplayFast.packedGroup 6 0x112c1bf40238eca05443ad841906260d0c07680531d8a15d466b86c9091e26e421e82f114523984255811b0fce011c3fd804d021e107400d80ae80432cac1a18052803b2cdc26d8247166a010c0d5873b062e0f140a888a503420c743b285c907122cac0f588c30395005e59b82471676136c16082c900a2005c59a8043008a121a00bc3431cea091c15c8dd7023a365c1618d490e6e03f400880d919820a3429b8987166626e473088910d1e272c59b8b3b00a2029c0698ceb01aa035c26d82c1059215547978eed01da048c0ab8131166200fc3f380170c96335c17886ab0a1a011c3fd8171009a11b403085350645005e2ba8b37118a25ac06287fb008e276c7578413112a1d3a008cb371676136c2aa801d06a20c3c1a180ed0022119c1814011848e0ae45998b3b003a0d4459b830f09b604741a18043004226e406d8ceb1cc239d4247801700220454757855501da15d4762834f0472019c1618d490e6e365c07e8253165a375c5b48f2f1dda2ce479f806300a601d421e86511982335c364898708a625ec4be809d051a0bc404d8a29016e1aac02387e7089e12640974021848e2cdc59d8555003a010c1a184db061e1174076809f06a20b04164802105b20e84181401d966e091c59d855509b62da416082c900b200ec12382b9003a00b41a18052803b091c08e803b00c63cfc59b855500ce2cac00e831b0045016659a81ab080a1cec18b8535078a05441f081a1063a028401a838900ee022c5a385870701014e59c8b3b0a8e2cc40058b2e805b2ccc59d8a1b165d008e660824716561b9408e82c30572375c66b82f11a921b2479f8b3b1b2e008c59785c7005a02a40a1855d115e14846d58343001500b612382b9166626e47308f2f1dda3b142478dd7023a365c1618d490e6e03f4660828d0a6e261c0df85930a4e1f9c73a822b166e2cec26d8b69094e011c3fd8053005a107402640539dda006c3aa806a8047091c15c8b331676286c5974021848e0ae44dc8b32803b091c15c8dd7023a365c1618d490e6e03f4660828d0a6e261c0df8b2b0dca335c1788593166e2ccc59d801d069a26e4029401d966e2cec26d831308ba01cc123801d13720b6200ece7504562cdc59d84db0042007449f8023048e3cbc7768353005a3abc01f818113721f9c0238e610b560162031c24705722ccc59b834305f210ca01dcb371676014401d8343025101462c3856b027900ee034803b008b091c2008b371676136c5b48555166a06ac39d8317078a05441f0822d063a01dc2b1403b80a2091c0348401023a2cdc59d855500ce136c5b4803b1d5e0c5439d813502a201140778755060a044c1f883ec80a32cec27c8b2e8077091c59b82c900d201bc096803b166e091c15c8b330686018a01dc03b008b091c15c8b33135a011446783da808b2cec59b8049060500ee1238b3b166e136c3ad82c1059204c4034806f025a10045b48cc101d603bc01d81a10226014412382b91bae04746cb82c31a921cdc07e828d0a6e261c76281bf16662cec59b855502b208e424a8397165a3cbc77689b9139639843038a290fce01f443380450686357c09e8225091611b473a84ed00e101f608e8d971dda2cc405a856f012e1e94135804708de032a038cf4102c501be123811d166e0ae45998b3b0aaa019c26d845d01e204d41a1806280d3091c16082c916760eac03440639676136c03184d280d32cdc59d84db0391018e467835b06ba0be4075401980c6006459740639b2e02ca02ecd9703520334355851302f1016635587fb00e1014e26d889e809f2ccc10683430dfd01367978b3705320a7c25d8008804f009c2758058808f123c4e3403f9d8a0402017c02300360132016cb37062e101404785590eb60c1403f874105c5009e12381c7166d002e2478ec5032a084c00388711396210c7308eed0276375c6cb8e75167222940178b39114a123c003800b1d8a065410988711396210c2c28e61031e06c4776813b1bae365c73a80270aaa1f34212810302f610cc0f18069010615b423283c5008e0be43448d490082018c4be8eaf198201f44c38a29051a22440168f3f16723b140ca8e7505ea098c5958cd70d2e1b94178844f02c500b605a804e804f2ce44528213000e272c09d8871166e17a401382f707be0c1c07f803112ea25e4304819b15160422013c007042621c4247800b1d8a272c42185851cc206c4776802700a60b0c271803f061a118426883db13d20c7427f84f3005a26bc66080830272039c2ee80e10281014e6a48273032a084c00388711396210c7308e750276375c01389871122365c1f58dad04be114c7968b3716722294247800b1d8a06c477682dd005a0a340d980f91982045466b8cd505a6279c75780a505be28a43f3813300a626b400986230c8e1fd40c483210ba222fa029c5b10c021fec50f805d13c900be5968d4b0be217641618059061a1cdc03a8f2d005e27a407e898700623304129845311220a3405a86ab0a4e014c3f3866b0ff604ca027c0ad00dd00b627f8e750276375c4c38891032a365c1f58dad04be114c7968585042602d432c86ab0a4e1f9c09987fb0cd61434141813103c23abc16085668017001c10988711396210c730818f0276375c7768e75036e06f4250809902d2116c0208063166e261c44882a104e60b7427f86bf0062))) (q (q (ReplayFast.packedGroup 6 0xfec32086ab0be2398404880131a92262403640199662001c59a807b002a375c59d811d1d8a084c2ac800d165e3bb473084050086171c01c8106802b001c59a8011086a007a005cb31023a0fac0cc84e91b5a067c6af8b2f1b2e33540f986590f3e0bcc0058343002a0a4c00b87f9137a375c071838a802f39d44e58ec5000e3ac40068f2d1dda060405c87e702661fec1e7866b0d560d5c73088c3053500565978b3b0a020d0c139400b99aa0d0c0058b2f16761404139400b833e04740cc84e916620fac6d68d971abe07cc32c879f05e63cfc0038eb1001a3cb477683430526002c0c08017023a06642748b3107d636b46cb8d5f03e619643cf80071d62002c0c08e75045602c459a800f16763b145978015037602c408e819909d22cc41f58dad1b2e357c0f986590f3e001c59a8ec504261564758801b0706113c3208e61011a19ac448825b019d0056068810b0cd61aac32683fb0c82398447d85f10122004c6a4825b0029005e05c87fb0fce05d200ac8af1bae038c5948cbf0c25004e08e8213000e2cd42ac8b3b165e095c16282750d1609ca005cdad023a365c6af81f30cb2003c59883eb165e1fe44de8dd702fe096a003c00f1676003479681991abe2cbc008811d1b2e3bb424780151cea001c4dc8e6100162cac66a81f30a6e004c59c8f3f083e005c1f5821302763b1417a892d1bae36b405a815f014e261c11586ab0a4e3abc3f3855902661fec023810b094e263c01782b4802f00440098b390bd2003c0058b2b0d1a0194598401386862cec59784f904e5002e59d8b2f00262ebc0058343137d002e0058ec5002a2ce44528f3f001e26e47308e75000e2cec59787a11bae04746cb81991abe004c46782f91982064c29b89871122029c1ed86e51396123c0068f2d00223bb45988dab007a1acc50e81d90cb2335c0108413019e28a402e87e701bd004e00983430c15004e0168b2d002a001c0078b3b165e1e846eb89b91cc2272c73a800d1e5a06646af8011023a365c7768b39114a17a40058b311b5600ac3cb803d068614dc053877f130e224427d84e5002e160c3cc80130c9212e402d8cc1131e252400c81d31d5e1aac0138028802f003c00a89b91cc239d40038b3b165e1e846eb811d1b2e06640058b31005614dc4c3889100222ce42f48b2d0f2e1dfc053803d1b5622946a486e5139600347968d5f1dda182445881a3088e0f6c07a8cc10be6122c00c84bf0d561ea400b8cd7004e0cf43f381330ff6103c134402992b200a2005c01516762cbc1a1800a805b2cec271834309f500560078b2f1676286a007cb33001e162c59d400f9666086c5978011001e1c1c0608b3b069a00b2007c00f000e2cd2007cb33165e003c59d858b069a1592007cb3b00222ccc00f83c50ab206b2006c00d002a2cec59a8b2f06860cdc184835102aa054422d827300462cc2006c00f001a0d0c3ff4023965e004416e84f90d7e00c200ac0070bb200cc59989b91cc200d40cc811d1b2e00cc6eb8d5f002a335c0f98b2f16662cec50d80a71cea14dc4c38b2b0dca00441558eed1d8a123c17c83db198200844d580cd0a4e0d0c0118343165e2cec26d89be80472ce479f800b0046229421e8b3100621c2420989791516058c4928197131d00d61a18432806700545958b2f0f422cea00ac0150d1a2ccc10d80e50b162cea00acb3b002a088410f858d084900561a18033002a39d400882ab023a15540cc8d5f165e365c77680ed08663b1403c84ef1106123c7308cc113562bec2c28309031e064c02983530a6e015c2b7812902d601441bc8dd7166236ac08a8041130e192c2a380191d5e28a40518f410c3e058a00ac0111666086c2c5801480672cbc0198b2f143500ce1a48b32805b0414599401d9d8a0072014c2690221009e14a80b8804b365c5988dad07d602aa010c1db1651007620881250cd500264c885af0a12002200ac0c10e0d004600a8b35048e007459d8b2f00422ccc50d801105ea009459840119676012400a8b35091e3b147578247003a2cec59780211bae04746cb8b331436335c45e80fd00222cac2e380271a9203e40538a2900ea261c37289cb114a2cdc01186891372398473a85551dda0c2421987b906a20be479f8789198200cc03382f1089e12640b1402586861ee400540238686078a010c7a102762cac17a8b30803b2cbc59c83430f71005600e8343166e2cec39d8151048e10140478015166e00343ff4015860a04ac08b82e3002a0d440428b30803b091c0478b371676007459981c30b16086c01280c3022900761238b370356007433f82470d1a047459b8021011e004459583c3078a0152010c01d0cfe091c3468b2b011e004410f802105ce0c12010c24703562cda00ecb37048e06ac1a183c5166e007410f87fe803b2cdc123811d011e004412a801d093e2cec2aa84db0356101429a8317078a0c141f08345063a00d402f80290711007659d8247166e136c04481aa80232cdc0088221043e0d0c21240179b2e14340eb840a8023091c15c802d048e0ae46eb811d1b2e0b0c6a4873701fa004406c8cc1051a14dc4c380d319d6035406b8b33166e2cec2aa84db165a3cbc7768e75014e005c59c8f3f003a0084011824700222cdc00b8b3b01ae035459c801d004202ec39d815106860452011ceaf00462cec26d8351061e) (ReplayFast.packedGroup 5 0xdc1a1847706a20202005c00700161fe445d812680132cec1a1843e800f0d0c0128001030e0034274800b16620fac3cf801b111a1fe46cb80151666000c65f8d5f165e085437f82b71a92122c46f847d04a20bcc2c98dad16521c1401584a7000a009c758818304d23bb43fd8471000e2cbc59d84f904e5001e79f8007001212840dc875706fa33540a7402b965e0a12012c01b111a00046cb800d002a2ccc0018cbf1abe2cbc10a8b310dfe0adc6a4848b11be0fac00587f916520094242401b965e006c1424025876a398200dc001001a32fc6af819300562cbc59880dd056e35242458025030e13a400583eb0f3e091c222801b1d6206046cb8003001e376446f817d04d209441798593017236b45948705005a10a425081b91e7e0df466a8eed029e1fec3ab8471001100b6000800d197e357c0c9802b165e2cec59880dd056e35242458025030e13a400583eb0f3e091c222801b1d6206046cb8003001e376446f817d04d20944179859301723cb41768eed0ff6001c21f402b801e2cca003c00701e500a600380948047001c05e4021800e1f5459e401f800e29c200ec0070231006e00386828033001c1af4017800e03a200ac0070191004e00380be8023001c049400f800e07f2006c2f50889002e00380011b2e32fc0058d49051a07f4599800303f2357c245400b800e07f41a1800b19aa00046cb8cbf065a36ac32c8d5f0325002e003800b165600046cb8445048e03a459d8cbf16522cbc6af8191032633ac32c8dad1b5629c416f8b33000608340fc82af13c203dc6a481ed0ed2105c246400b8002365c65f8b290e0a0642003c34304e6001c59d8b2f0a02008a003c007166a2cc4109800d000e2cd40078b31027e002a006cb390b1a054a005c007023a2cc41f5819909d236b4758800d1e5a067c6af8d971dda002c5958cd703e619643cf82f3002200541498dd7016a060405c87e7002600347968eed000e067c08e819909d22cc41f58dad1b2e357c0058cd703e619643cf82f300220a4c7588b2b002a375c05a818101721f9c73a822b001e3b14597813300321fec1c180d1115e15c40ec4013965232fc009811d033213a459883eb1b5a365c6af81f30cb21e7c0038eb1002a375c05a8181166a3b14597866b04d23b6476d818d02fa0fdc04340138ff604ca008c00f16020042005c00b00222c040074011965e2cec28082728017002c5988011083e001c59a800f16760474762819909d23ac40068f2d165e365c7768e75068600546eb80130016357c0c98cbf0032357c0c98cc1001e1a341a24013814e261c05a8181002e02e405887e702661fec335801d0c9a)) (q (ReplayFast.packedGroup 3 0x7c26d8009042e24a43d381dd03910026000801f0686012c3ff40078002007c16580030572001c1a182a6800f000c10c8217000a2cac5978b3106862cec18e865705ea2ce2002c00100522cba001c01f16650006597800d1a92003c5998b3b0012001c5958445048e005c59483430d9a19d40638003069a2ebc18e80011e5a2a641c3816f0031000e0038b2b001e0d0c3668b290cea00346a48a771e5a1594000c0011b2e061c0078dd9197e0a340df800b0a6e261c2c98b330006002479f8eed000e335c595818516762ca473a8005068a08ac7588e6100461aac0e781211abe0692006c00f1666001c59582db1676) (ReplayFast.packedGroup 2 0x30002007c59982b9009e2cba001cb3b0002007c59783430096000c18e800516562cc432b82f51671000e0008009166e2cbc1a1800305422ce410b800516562cc407d80210022004c003827305ba274c08f801c801300041a18003165e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008848000000040000000000000000004044020000020040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008848000000040000000000000000004044020000020040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008848000000040000000000000000004044020000020040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 53, 77, 86, 90, 98, 174, 207, 210, 215, 219, 234, 251] 0x800040008848000000040000000000000000004044020000020040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
