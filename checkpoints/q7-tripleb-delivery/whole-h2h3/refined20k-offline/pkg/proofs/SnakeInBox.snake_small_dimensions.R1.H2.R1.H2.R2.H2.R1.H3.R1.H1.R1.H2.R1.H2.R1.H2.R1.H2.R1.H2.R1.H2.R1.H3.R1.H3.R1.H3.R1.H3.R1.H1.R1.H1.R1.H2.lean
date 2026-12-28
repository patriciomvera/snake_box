import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3646b897)) (.fork (leaf 0x10f18d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x73066)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1111a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xee1d439833) (leaf 0x122814))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16625c49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc53837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x18622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2f45089d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844f891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11318f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3646a855)) (.fork (leaf 0x13a2444688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c460881)) (.fork (leaf 0x1822c457831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c4d81f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xb7d68236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc2782f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a869) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744a893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea354698c5)) (.fork (leaf 0x15226444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x138840))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11a804)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x10416f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844e891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b859)) (.fork (leaf 0x1a224446889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ba2744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5789f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432855) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5602c)) (.fork (leaf 0x1822c456831) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e26c4781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xbcd722e2)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21bc3584f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104177) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc29833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10ea1b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c718a7)) (.fork (leaf 0x17a2744681d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb1d5c2b6)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x16224447889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239471865)) (.fork (leaf 0x1422744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3646a855)) (.fork (leaf 0x19a2744688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb9d6c236)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12222408809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623445883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4578a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb5d64234)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021c43786d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14e29451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae35469853)) (.fork (leaf 0x20220438861) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2bc5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d454839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x5d03a)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11d88a)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23a473869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63897)) (.fork (leaf 0x19e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15229c52889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5989b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x1a626c49883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2e45b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x18624c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xb0d5a2b2)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 2 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227c48821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12223c46889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c234467891)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e63ac71863)) (.fork (leaf 0x10f19b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x19a2444688b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e2844f88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xb8d6a236)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1822844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a25449815) (leaf 0x106605262))) (.fork (.fork (leaf 0xd219431845) (leaf 0x20230440841)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1922a444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x110a1f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb4d62234)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x1a228448889) (leaf 0x130830))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043c871) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x112a23)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x13a26c4681d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1da3ac668cb)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0xda19422825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45a839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744680d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x5a034)) (.fork (leaf 0x1622b448831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xbdd742e6)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c64869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0xf61cc31833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba35469895)) (.fork (leaf 0x15224444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xb2d5e2ba)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e3346584b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14224446889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10615f) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c234466891)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea39471865)) (.fork (leaf 0x1422744d81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x4e01c)) (.fork (leaf 0x1622b454831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xbbd702de)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c22844f899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x11018f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15222414809)) (.fork (leaf 0x1722d452895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc3585b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x10e1a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132834))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc54831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c4d88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb6d66234)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1a625449883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1722644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c69897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x13e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a32c6288d)) (.fork (leaf 0xea1cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235464859)) (.fork (leaf 0x16626c49883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe619431823) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635c69853)) (.fork (leaf 0x14624c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1f63cc758e3)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1c22844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11518f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2d452895) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d439865) (leaf 0x124898))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2444688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb8569236)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e891) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1aa34c62895)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc56891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb4561234)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x10616f) (leaf 0x121812))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227448821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16228448889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5382f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e2bc53827) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12c828))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x5702e)) (.fork (leaf 0x1e22c456891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4d81f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xbd5732e4)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x105177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61dc39853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x131832))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c71867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xb255d2b8)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c22844e899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a224447889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xba1540e815)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd219422825) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44688b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x87)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xba56d236)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10d18f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1322240c809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10e1f5)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x1762744d81b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738af)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x13623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb6565234)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1021c437869) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16629451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c4c859)) (.fork (leaf 0x13625449883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x20220430841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39452865)) (.fork (leaf 0x1422744a81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63d479873)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x116a2b)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6604c)) (.fork (leaf 0x10e1b1) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbf57723a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21bc35867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x15e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12689c))) (.fork (.fork (leaf 0x10614b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a23346288d)) (.fork (leaf 0xee1cc31853) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1111d3)) (.fork (leaf 0x18628c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb155b2b4)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844f821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14224447889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1422744d895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x105147) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235462855)) (.fork (leaf 0x15a2744688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce31c53867)) (.fork (leaf 0x14227c4781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c22844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x16a2cc52895) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd219431825) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea35469855)) (.fork (leaf 0x11e23445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc56831) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb5563234)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x10c16f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x1a22c448889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043c841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1de3ac678cb)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744680d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x5b036)) (.fork (leaf 0x1e22c456831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d80a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc598a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b869) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3346288d)) (.fork (leaf 0xf61cc29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3345686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x105603262))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba35469855)) (.fork (leaf 0x19224444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xb355f2bc)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646b899)) (.fork (leaf 0x16224446889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e234466891)) (.fork (leaf 0x1021fc3783f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x4f01e)) (.fork (leaf 0x1822c456891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xbc5712e0)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11218f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x1822c457891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1de39c638a7)) (.fork (leaf 0x1be2844f89b) (leaf 0x139842))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11b806)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0xee1d439853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x13625c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10d1a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x202384688a1)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10e18d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x6b056)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c72869)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9dc17f859112ce173a1abc82506ab1fac42a435395da255c2cc85ce866f2bc42798a450d490cbe100830f0ffa223a196c56115f90cae1c0838900c20edc0fd41ad922a06b448d431982860e9218bc6e90dde0b9a18ac771061f226c44a8200861b2bec278889b10b10c262e98aec85f30d1417bc47d08a90bb62408ab315ed0b9e49282e685d70afc16081f285d30b5447982e792520802172c5d715d90b8e50f86c485c301fc10342df88fa11fc3ab42dd8ac2157457680c905b703cc07a81fa85b32a5c544845c85af22cc45b81f885ab2bf447781b311e50b4e7d18fb284e709cc6f542d184e637a2167c2731bcd0b361398de4859709cc6f1423f847e33fa164c23f19f90b1e11f8cfa858b08fc67c42bd847e33da122c24519e10aee1228cee8573091467642b7848a33aa15ac24519d109361268cd28567093466842af849a333a154c24d19990a9e1268cca854b002c66142a184d231aa14fc26918d10a4e1348c66852309a46324289848e3122128c25118710a1e1288c3684af095c615426d84ae30a2121cc1b04da090c606428584da3022131cae904c504b6572812c85071b2c5bf86c884fb1b3c32886aa84ef03a457742739bbe00046f0427199aa196466b426b8ebe1d843b18765040222b44578b0e84bf2bc43558b750d51093e2ba8afe849b331c10f8cc8848b339467381498ce62bdc0a48b00848333545a18cd6847f33cc1178cf48477166c57c40d9996632c46428b3d190d033e64d80cf1939002e0058cad1936327411c800b04ce09a465680d918b631ac63e800b04d2091c65680d9195e324c64a8c85190e31e4634827118b108e66378b3b18e1036664e8c9b18a22cc4629400b84e603641348c6d04ce317c12f8c4f04a230fc11f823b04820914126823900163ec47d78bce8017002c5ee423984722faa126c24d17e909161228c0284830904609423b8476308a11fc24f186103661348267048e094412b8c81190631bc6388c6b18b631746288c53189630e461580d9048608fc6058c0d180e2fec0708bf881b3306c60a8c1701b209aa139c26904ce091c64b8c99190a321c1378c7d18d63174138cc4918822cb4621426f990e32146378b3718e109b61368bf7040a2fe2136c23f17f509ae2f58aee84d331841148c6284cf091c12f8c4c848f099c1348247048608fc60e8c1f182e302c6068c0717f603745fc426984ae30b2133c2511875097e12f8257049e30ba12fc2511879095e6128003184d0946619820d1869093e11d8247184108ee120823b18210906122824118010916126824517e50936126824f1f5e3eb45e6424f80162f6a126c23917d1091e11d8243181d08ee120823b17fd0906122824117e1091612282471f5a3eac5e5424780162f62122c23917cd090e11d823f17f908ee120823b17dd090612082431f563ea45e4424380162f5a120c23917c908fe11d8bed047e09047d38fa5178909060058bd2847f08e45f0423b847608fc7d48fa7178d08fe0058bd484772f8c11ccae917bd002e5728bd0801300245b9800a846f00245b8800a846b00245b7800a846700245b6800a846300245b3800a800f00245aa800a800b001458f8006845f001458e80068453001458d80068007001458c80068003000458b8002843f000458a8002841b00045898002840b0004588800284032bac5738b0a83f72ba45728b0883f32b9c5758b0683e72b945748b0483df002c571800883db002c570800883d7002c56f800883d3002c56e800883972b6400541c99572002a0e3ca730015071641080068387207c00341c1903a001a0d9c819000d06c640b8006835f205400341ad9026001a0d5c811000d06a6407800683331f7c00141978fb2000a0c4c7d50015061e34b800683071a5400341818d26001a0bfc691000d05ee347800682f31a3400341778d16001a0bac689000d05be343800682db1a14003416b8c82000a0acc63d0005055e31d800282ab18e400141538b16001a0a8c589000d053e2c38006829b1614003414b8b06001a0a3c581000d05162be8006826f15ec00341358af2001a099c545000504be2a18002824b14f400141238a76000a08fc5390005047629b8006823714d400341198a66001a08bc531000d04562978006821b14b400341098a56001a083c529000d0416293800681ff149400340e389b6000a070c4d90005037626b800281b7001c26a800481ab001c269800481a3001c2688004819b001c26780048173001c2668004816f001c2658004816b000c26380008157000c26280008153000c2618000814f000c26080008123000c25f8000811f000c25e8000811b12b4004408b894e0022044c4910011021e21d8008810b09cc002408384de001203cc26d000901de135800480eb09a4002406f848e0002036c245000101ae121800080d309040004065847e0002031c23b001101860aa800480bf046c000405d822e0002028c08f000900de0458004806b02240024033810e0012018c06f000100be0358000805b01a4000402b80c20012014c0310001009e0178000804b00b4000402380520002010c0270001007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e00080170005004600080150005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x36246c58d7d16a635d2265ce51113a394a264c75115ed106617d8b35060902fe57680c1166602fa1d4c4191601081e0a183ac806b2bdc1078207075a00d41a8432395f6156c4b182f7861e12ac10042ad82822bdc3d942a5924e248c587429f916a22e414ec2f716050a2620f816107ed09be41a84eb10a909a657c87bc84cf0c841918aef049b15cc301424795f6043408d8852848b0ea45804241840a137a11fc2ad053a0bea067cafb105228f442e40cb95ea1cc45ca872c8147193c394400b8482132411f824504a2338c126829f0512002c123826704d2330c6588cc518de09bc0658c7118de32cc6588c411886028c2d38aec8197312462e80cf18e231bc6598cb118a2314c06585db15dd033e6358c5918d231fc64980cf19510a261448c79054a0364647429f854a036414f8c931956002c66244c99a02342a120cd1f1a3a132468682411a1d13261288cdf05760b24159cd011a11094615984c9052632ac128829f192913266608293194a326c64e8cbf19662cfc658429384a23244647826f04af090c63a425184860a2463d424385261324265825104ae131c12144cb897a311a264c4b518ad131e60a8517182d13166e880071ba5130e70580051c19130670c8afb105a386a1e0c3c115de3b7c1938ee087833b7c1e08ee088db3d2c1f28f4c807700ec7bb846d1ee900ee01d8b02897f3e4c11b8f9485433e6c0048f9c853f0a2463f82a1096a099c62d4289853e12fc25e8288897f12d462c44bd98822bd4621832c89772bfc6fe880d1bfd081e1038af689730ccc19544b78cae1ca225acc510102314a258ccb1196612be319862d040112b67258e5f1cc239447298e4516be38f2255c7f110b9129e57d885710ba13c40d48200894b257c4ac8b0e892f11b453c845e89271d8c3b0830e8923154c57e448f83860802246c891111606bc284820089171cbc57a44898b1e139c26f4487905228f451b448195ee2bbc2b38605029e1d5a23fc6c508e20474100447b88de1dcc1ce447791da2bf2239c72715e911c6361816f0d8911be3bb877b061d11ae3e1866b0d85116e22d8b0288d31ee43014465931a263c0fc444d8d4e2bc2225c82915f5111e577860708661116309820088831754576443b906e20ec0fc4351876e0ee40fd434f86a20d3c0f9443987822bba21bcafd11e62eac47a443395de181c09b8602886323bc57e442f9286251c100440b8dbe2c3a1f2ca4715f50f861dc81290709085e1dc8129070d04961d78b450751037e6c482171b1500fe2a885ce807b1bcc3778b0e804300845688af880773dd47bb8a8b15f900ae3648b7b0d8d009649d89350401008e1f08afa8043008c012803b007e2bec01e8af1004200ac06f812501da0f94001840b15f110b648c8afe872734ec6a8438b8ace1d5a0d9c7f1040103b60768aee824b00f45788afb00762bb401f8003040a29141cd83fb0249065e3c68af8824b2bfc4ba8afb15e22914576838b079e0e6c1ca8af9032e049409a811f04021f9c1c981f8832f06cc1e78afb15da173c2e68595032e07e43258af48857192c57a43a191ee2bf20cbc7e70742065a1f8c91f171224720cbcaff1006065c48e41b395da0fc40d985cc88532bb40a7814b0b9910861ce8856883b3d7c1198f6087af04d40a3860e874304dc10040ef95de0894077424f81de2bba06fc0df00762bb41278af487371e7457c439984021fc447b40e995de2cbc074424f8aba2bf206fc0df15f10206040824f15dd0df673a8e8a86af298c41483d686a73bb41188eee82af3e041be40df80460084012803b007e00ac57d803d15e2037c1a98aed0732000c10283a115de02045978afb15e22bf457683990f3a173c2ca87bd148a2bdc1ca839b06ae07e433581570eb5102e57d8af1148a2bb41cc840b15f910464b98afe881b1d6c57b440b95e21e741e78afb0fe215641fd820088130d5c0fc4401917a230c17d43cd879a3e2a1bec3cd1f11037e1be80df078325e457f40df80762bb41be824f01be0f0457c43fd95e21e741fdcaf10d4e05e435243f1829a0fec10043e595da0e2c1d08af886fb00f401d803f00060814577808107e22bec576838b15f2049657d8af1148a2bb43ce83950d4e05e45768aff12ea0f3c1be8125079e0df457f83e50ffa08042ab8af487f72bec1be81c110a5049657f8549024a08041f9c7fd12390fc65778081007e00ec5768afb007a2bc41c58a450006081457c83cf15fe25d45788aed0f3a173c2e683950d4e16540bc81b307ca200c0fc864b15e90f9657f891d032e07e43258af486fb05341be43e184020c3c41287e710b10f763d686d10d910f5e5e18a3687ab1b4436a8b0e87a73cbc1dd8f3087a322445bf888e879f2bec42a8bb310a50f367c282351f0d0d4e1a98aec87832bbc28983c0878f2bec44c8a4910ad0f0657787b90b22180a1d1c80303f10e86576879d0b22173a1a9caf90f3a0d4a1cfc14f02f608021cdcafb15da17341ca814f02f60c3c1cd439d912e2264587439b84021fc4429435786ae2bea1ccc96712ae0bfa1cbc15104010e563528af08727192c57a41b395f6054418782010366214a1c8c803110d0e2e4b08afc86fb06cc10042119b1208446c5437791122ecc44342e985d22bf21b6c235092502060408af70aee2bfa1adcaf10f3a0cda1a9c35315da) (ReplayFast.packedGroup 6 0x12f414885891b7512f625185871b49128e23685851b2111b621a85831af510d621a84f51ac910d620e84c71aa5107615e84bf1a790af615382bd1a510a9e15a82a71a290aee36e81cd09a504c621a813084ab128c12a424384860aea142c24319420a1425e8cb8856b090c15a846d194500ee20e803a8b7716ec01d45f79e5a3cf22facf2b1e7917be7968f3a8bdb3cac79d45eb9e123c6a2f4cf091e31179e76583c08bcb3a8c75c45e39d463ada2eecea11d6d175e73a8e8c8bab39dc74545d39c9a398a2e8ce4f1cc5173e7278e648b9b0b3471c42739b5e09ca2e4cdb104e5171e6c38d9a8b8b36146cd45c39b0e36722e0cd591add16fe6ad8d708017002c6a442c98016351a15dcca10569090e15d824318ed0aee6398c8c85433e3415042b39f1a3e4211cc2391a610a1e11c8d2e801708e40058d3284a30a1c68b42398b7e0acc16482bb0472094467045bf850e346a2dec2871a310a867c782a0879b3e0c1e6403b9ee200ea27fcf6d09fd10767a4841c8b773d1c20e44b59e8a12d22dbcf43096912ce2d88efe87833b7425942d19db60b421a9ced906a60f04773435386a63bd22d8c5af0b623b4c1e08ee28b630d4c77845af9d7a169675485a39d26164e73e858d9cd6162e72a84cf9c7e130e25d8e2a859b37ec16642c79bf20b1a162cdf7058913066f982b889770b2c26084c31be212ec70044c38986383a260c4c11c3909ce6e08272856f36fc15b42a99b7a0aa2262cdb905210b2e2c482cb098a36dc2678dc6898b13146ea45899b42161e6c685859aee160e6b084f59a9e131e69c84bf9a4a0af61538d10856b32dc14242a7897a12fc15e82b519b232d415344bf9a02340a25ecc9f08db31cc644426d980e09b2169cc0504d90a8616982a1097e3e62150c2a11f410b4e169846d097e3e5a236c2a11f3d107620e8f5d08da3d4a20ec41d1ecd12d625a8f5b08da3d4225ac41d1ec912ce25983c11dd512ce1a98ef885a30b441e08ee885a30d4c77b42cf859e0f0477242cf86a63bca166c2cd059e12ec70442cf8986385a166c4c11c490b1e16382cd0976381a166c4c31c290b1e2608e22858b0b1416384bb1c090b1e2618e12858b130471042b985720b1425d8e02858b130c70842b98982387a139c2730572133c6e742b9898a377215bc2d1056e133c6e642b7898a376a154c2cf0552133c6e542a9898a3762148c2cd0522133c6e44291898a375a143c287058e08e466e82b8850f34046834285850a0b1415b82a919b50a166808d0484db0a4425a84bd050e09b414284c6895713d40228aec891325d457f44398ebe2bec3b187650ec2080425284aa83532bec187820110b606a4446440b924e248c20582e68243087c0b3813d02410c9e2448327087112264a483008673087c19c81270241106e102848880af014c02b8a630d8500fe5768595007d09f613e8af085f30be4581431f8dba07346598cb10c3e1864269810b15d9002620d8009063e126c25942e595da17445c182e488bb2bd43988b850e5d056e11783b9027206dc094815a88b32c0c22e8b6508b103a607480ec835b06b457f458188ba2c0a22ac4551605117e22f8b02874b0e94580457f8eb22bda2bec75515ed15ee3968af48af31cac57a45778e622bd22bac75715ed001e00387d68adb1ab4578456380021f92119c23314ed158611a8ac0895300144114237846e12a2062c0c515d9157e2e78aec8aab1734576454b845216322a3c8f515f9151648e8afe8a87245c57f4541923e2bfa29fc8f115f9092600082488a7b23cc57e42318462260229dc85d15f514e642d8afa8a6f087c090433184620cc2038c20d00e103260648aec8183030457640c381862bb2063c0c715d900e61028038874f0e9c58043af875e2c021d6c3ad16010eae1d58b008a6b08bc0ad443d846610f20cac19515e1063e0c78af080cf000c033418b83162bc20c8c19115e1064e0c98af08a67087c321420b84162bda104c20915ed08f6003823c841f083c57b45318d522bc2297c6ab15e114b64298afa8a571a94578452990aa2bea293c85915f5149648d8afe8a47245457f45218e522bd2073c0e715dd03960728aee88af115c581451f8c122bba28ec20d0a8d13f63018aee89f3182c57743c38c0a2bba1dec78d15f10abe3038aee852700242594257877a0f0c5864045808a2bec27c8af084730abc11c8cbb197a32cc65880d9052608e465d80d9196232cc65e8619193a3284645825718de08ec638429395da03ec64d8ca11916095c637809d18e108e627e8293193a326c11c82931936147c27e851d04ae32346398291096a12f4143826d098e0a146028b23180d147e1498c9b09fa2bb46438c8b0a3a095a11ccc85191608e412b451d98de025c63840259d4a0094753418d831a2bc228dc0a1013e07ca28ccaed0f2e157418445158626254c17f450595de089402980e48a0334d436b8d36867f0cfc0f940eb81d62bba26fc2051056144426f44c7898e3062149c293194900ee01d8f7a89ff00ec7bc44fd8526329a25ec4bd188912d625a8c5489f72bf43fb896311dd138e57a855b09b9138642b8afa89bb2bd43b1872c89b72bf41898afb0fee23da26ccd890ece362a26bcaf50ec2194439844d59d4a24ac75344d38dca075410084d1800a07ea267cdc504d2370a266cd971b32))) (q (ReplayFast.packedGroup 6 0xf063748ecd078120163eb8f0490031f5c78347ff8b2a165c0fc45898b122bf224dc48308260c94115849b0525163e2c786008ff313346ae8d668fe71df43bc8200818f031c59080c48fdb14fc5d3853c865b0cb457a46998ad610b2337ca630d3219ba3f3ccb30c3232c23f2caff125204dc29247e38f4a14aa3f0cf2f0f963cc23efc26d04e20af41c985008e6b1cd457f47dd9c8a389c71847db904a20ac0fc47d3893e2c0c5658af8879720a451b42c987962c02005c27105921f6c69087d90fa6002a3edc28700151f663a08d0c8faf3bec1a68efc84e3335466b87d704e22bd23ebc12b15e10b4e7ab8a6284db2bec136874715da13dc16946bd8d7a2bf2374c6e915f51f563ad8aec8fa7094411c46278c4e2bf23e8c41507ed1f3e2808d0e8f9b10541d2404b8096008401c47cb9436286410047c9996603ec6584123824603840fc46b595fa1ad457d41ab838206ac2a1464d8c9a2bda3e3caa71566117a130c2490ed2098453188868f8b2bc40fc864b02291f0602080388f7f041c08c83c28f7b192c29547b781c2037427e451f8a3e041427e41c5835e071232ecaf70ace19723d7cafb115628e429d462b8c562bb23d5cafd0b12157421847a397060e823d0c77b170216c2223caef04021424223479394c6144c2fd40498042012401c478d882e0fda2d8caf50ec216c23bdcaf50ec21954245477795e2293432b83948ee72bec52384e08edf298c28988868ed713840d8852882f714840bd857a8ed30974124475b92ce2bea08bc11b022e15523acc6cf0cca1b2a3abc6cf0cca0a0a358cafb061e1ac2356c6ad0a751bc657d889b0de11d5623e846080f72bc4367865104fa2de42b6407180f601c20a2c145029e0f0a3a9c6cf0401051e36886c4826b051c09a83c28ea33c8c799474b8b1a3cfa3a4cd3f0a010e2e57a87630ab60a1657a8579172215ea121caf7061e124c1c540d984860364142436f86de0eb23a3c2d3008a09b23a1ce311c891d0669a81bf1a6d1cf657881fb036e010c0ca473b8232113239cc89b0ccd102e2058231161d1cde580824516b20eb239ac9290ad21492398cf111e45094e57e858915ca094a397c6890a611cb615982a08e5734d43728d368e4f357c6b3471595ee1994364818108191c4e57b86650afe0604364442f913619c20a9cea5085e3a9a0a5c153029614f2386c57502ea1322381c3a1029a10c237dc7eb0ac51be613d827503e51bde4458bad11191bce284888a8de32bec2788a4f0cd10d5e52283568ddf34d436e8d368ddb2c0478f83d30bda3c9c79b86808d1b1a3457f46e99d9e164c76846bd9bda16246f7467f876a19fa35dc7f713811ae66c487791b151a8e3af86a28d6b1fc429d81c107411ac610082f70fe21ab65bc8538819f2bec3fb80ce8d57154c0fc410f865a1574060410b996632c4085810f03f51aa629981f88d4f05fc24546a588ca121a351c765161d01ce74e8eb280e301cc038469d9d663b1a34cc0cd016e042423f469786422bba34ac0590b5d1a4e08680ff07851a36346869185ce1492347c30f04021ff4448468d95fe2e242b58540822b14ac08a852e8d1728ec5218b0e8d132e4422646879e2a1a167938f368d070c8420c46818b7616dc1e684ff0566055c150467f87662c3233ec10902360f0a33dc8030fda26342b146798ec6080233bc1490749103e2078b008ceb0c045ad82fc8ce7359c6be46678cce2eb4337467195f613c4336466f8a16298c446466d948a19a62708ba70a4d199e2858a631115198e2a9851c838b07142a2439795fe2bbc2b98525035a0e5c28f465d8ec615d232dcafb061e08043f980ce8ca713ac0fc440f8766103c1d6464d8ec615ac2ba464595de25cc322454195fe0b9c10087fd0a81191657785730a2613f22a7c54f0a39190e27884e1023a1132320c4e5048118fe57b86650ec215fa31ec18702ee15fa31dcafb147a1fdc31cc529022e14ea1cccafd05d20b9c2ad83988c5713bc30984408c4f0b9c10087f10a8d188e57786110ad2147a144c3ff0511188657e87f7152a10c230dcaed12c213cc576855d0f4a157a30bc5530af1185657e820105ce156c2a3460d952e2bf2305c5210296122a304cafd152a13ea303c795032d026604c809b03e5181612081f88c07076c0ec858c832b2bc40c78b410329180627482408bff058c0f945fd94ae1b5436245fb910e222c0d5847e8bf313ac120434d934a2c0c1a68b0086132bb42ac8611061116c632a857885ef0bdc57d433f95fa156c2bd81530a790cf619e833e8b5f010404d815f007116960ed81d903e504f609e853686970d2c1a481f28317062c5a4818c836f06dc0dd81fa824b049458045a38b3a14722c9c96315f9163613f828103e5162e40185628b131fe457d42cf9e023b5416745879d563afa2c2ce7f1d35160e73f8e9489eb395c736429185223902269ce2d1c8113167168e468983131426044cf9b1e368a263cd8f1b51130e6b18d78897f358c6bf441d883a3542153c2a71a5912f66898d2c89770a9c69344b39a26349a165c4b3059616c478144b389663c3a165c2cb059e16bc76b42cb8572169476042b98572168c75642b98572164c74b42b98572163474042b98572162c73742b98572133c72c42b98522130c721429189760a4415c82cb1be912ee25d8e2e8523) (q (ReplayFast.packedGroup 6 0x20461a888109177137445d48e9824e0e0215bc14106710aa640082a884e720042e18d8304e6365c2e68dab0ba60adc1be87a70bba39242f48e5f0bda39cc474868089832004260491d90020ada2e4c8010b91246e40082728523200414849198af614842aa8105073d1756050805300710ec60a183b0842338c472584ad0b9e39cc2ea8e870bba3a742f48eb30bda22fc10886808f37192c3cd49178a261b0a472c98f10fd1c9e6cb84cd09b21c9a1e4cafb061e0bdc2788668829b053447288df03810b261e482c903f521ae285886a8e2b1fcc57a471395ee1c545c487128deb34d437a8d36922b2bfc3fe892507e1244e35c8af49223144c3dc8470914f39444538e52921f36546ae84c2841f0b241074853822a214c29746458c8a1f0c577490b8ada2de42974907870204ae0958af48f3f033406a86268a831cd42a047918f221e7c58748fd8a161b4c36246258d9e2bf436986250ea5083e1e4820e8f9b1f34580481b9602050c40d485980fa216247dcb01084e0c6247ccacb15f11106576844116ea0c22318caed0c6213bc2aa48019b6a08746d94239900208e447b8d2a847308e46a148f79a6a34dc5a78d2091eb165c30046258ab20ba230fc61f0c4a0802479c259049123c657887950fad23be402825d110d0c66580847d06311c2e3858af4837b16742cf81f8837306f40dc8b0c8aa3154428e48ed961e1d94547857a8a872bfc2918bb90a8523ae244896d060923a67438f3711cf3a747938eb3117e2072471cd0f097a2bc469f8d410e82238669084b291bb1fb457d48c389c622ee0bd8200901b3abc75884d51d22160a402c80d15fd19664618afe8b8f10ec32c444195da156430884408b87171c2e18d891b1636046ba8b531ae51ef624f8b028bd72a5457a45e78f822bc4102803903f201143de4035806a2c021e0c5e70bd50b161e085ea85530aa41624287850e350a400c2391a8917ae40085ea86a7200478b42cd86a63aac76242c7858e1af41668e3a8f530b1c71b47a7858e38d21a9c35310090b4676482d0890b2bfc559848515ed08763d38af50f52087457647a795e21e9c57a48af88ca22ea424c011115d20e60558848815302a441c433f867e2bd2467c961119d20be4178af489772be43dc84ba8f431e8457a467b906219ea303c60715f1168e38385530b4509be1378afa840f2c0423e82068b1f20d42c7486180a621823f6c7ed15f919a63348afa91b71c1432585328e931d2425ec5bd09792366577807d01d5235e522876a91ab1fdc51e852891a725cc57748d1849207ca467c55d119d0d3e1a78248919f1fdc54a88f89193192c29048c7868a2c021f8c3f115fd23163fb8afa918308140fc48bf9d8e0b4245ec5130d8522ee0fc866b0dfe21fa457c34b0ed121165788afb148a211433448ad8f6617ea452caff116a2a9c292488f89e62bea445c8b5160521fe32785328b1f14342c7486b8da61b1a417c6470ec215da1a0c341068607ca183caf5105e148211dc321060d027604e823b15d9219e57780eb164a03b22f4c5e70bd12186049815f0f81217615e880707261d04690485b95fe135457e485995de03ac593824e90af3abc30cc8051d860d4a080c1010c322bba3a9c6d30ea52156388870f03f1214e0c182008037007400d8cb31962042c0808aed0fce2bba428c4450c1d213e3da8aee8d3b3a7434e82d0909b0f4c580484988ca1fbc2b1484587f60c3a421c4cb15f521067288b5f1ca5161e2c382ce907f144c445457d8aea2e5c2be460d8c1a2bd241ecb01077204ec39b454f8e0215c42a740c7818e2bb241cc2d70cc520be5ce8472905b20b457d482795ee35cc26c87e39afa364a3d1caf109e61f8a343caed190e1e8a108c8010d0d037e06f8211161901de1d280770759209657a87a509ad208e5298a6105490e5e57b851f0e1a0e5a07bc0f701f2095c16d44cd9b3213346b98d7c8cb31444273c4e70481074e6c487f31b15073e0e781d3161904ae095865915e12086759881f9e6e3b1c79382d1103b200478a481b9602105c1d248199602105c1d643c987922c02073c0e51666039a264c7b50991205e02780e8902b1e5c2ae855e841f1f2c00181fa84172bdc1078b2f0415202640483ae8f372bc40958190831f1e543cd818e902709dc01980e48f6338f472d8e5d099638a426941c18a7618e40e08200828f1ec40a341cd9a6a34dc0e681d503f5111630884449023052412242af8a260aba407c0f701f22c323ebcaf10cae28fc29547a381b20ad43e48c9a8e8f167c28785f88b370254576823b0779025e1de859b012e2bb2376ca5711321bda374cafd0f4614fa25dc591077910761388d2115da1d1c64384bb07261f3c20e42d385a61bb2340c2d30d01179e37485e6859f1f5c37482ce859709c43eb86e904da1af41658f2486a71ba41a945bd84e216f2260c6bd09810b1635e82c4858f1af416345cd8d7a1732143c271050d09461388250854f09b413882a6847309c411c429184da09c435e829088db09c4136846c901709b413884ba894709b413884a31b45201e138826d08390af6138826d05790ad6138826d05690366138826d01b110d6138826d086a35fa2e0c00b0b8116fe00585be8b770b4c2dd403b85a600ea25ac2d3096916de16985b68bd71f5c2f545e98fae17a2168c6e905a1) (ReplayFast.packedGroup 6 0x105457a855d05aa14f43128923124e199c5788af504fa194423981750ee20a0c34587bb15f1199e17484ed11b21764513811b0ccd23ae3fb84768d332bfc49486988e2322dc2e382d68aa31c442a840a18eb612244b988eb0fde2bbc05082ea8e772bc4276873b0bb1246657a8a950cae0c1a483cacf15f1236657886d309da113227fcd2109fd22862ae80a3952a028a446c75b12aa0bf242ec66b11c915462b8855089ff157c27f480b8a2222ba2c7c5910b32163a097c12f0b2e1c14232892d0876162a3f7c75b12aa0bfa2c5c7ef0b1502f62ae80bc895b177425685e90bd9201e5658af889ff0e4c3e78270895b38f471984ad1c8a0c243d88e8709fd1b960a489988dbb1b74372820089ff3a742148eb31d0613fa17bc10502321b12023c66909de0bda010c021008d200608285548fbf04ac0c9479b911a2df444847798c1a0b641c683888e5b2ee423b46bd91460802046c08d15f11a5e581846308ea117a340c7630ec21a8c450820089ff3a6445f8eaf103a18647938f111e6e3c8c01d8f33079a12d4396815789fe055a315c46308ce2c32169c60d152a0e02046cacb01190b3e4a88946842325dc4bc8210857325e41a982d284e3254449d885c84db25dc49d895110020b3c35e826d04e20ae475f427392ee25e4139441d9276254420e462192a224ec3ef460192f20b4a2ebc9790d010b2e4bb89511276200416544f592ee13d22e0c9770bad0df64bb837c854f24ec153429192762544148446d92762544236455f9276202a251c93b12a2128a23dc93b12a2201a15ec93b0579036649d80d8872725441c9443592a224ec21a444792a21702005c951001635646b843cd92f20f320abc97902ad10a64bb8e70873f25446ab433f92a23552184c9771ce509a628b80e8811b02342038b00817b2584310408d960609a41f383df07d60fa45368aff1162023457b847b15ea1e5c2ae86fd01961d843b18afb105202f404e868709121a3c39c40bd877a1eca05dc9730a121a3a046c26915fe22cc45b88b117722c0c16183e707be0fac1f683e914da267c306846708c62bd43cb855d06120cfc065817b0a422bec4b089571052111c18280bd013a1ffc343808d063a2c3403180bb09ee10a448c84b8817b25840958797073e02f405d818d0c9613cc26f81f8888f2bbc22387b889730c3c37b40638c9604ac031879a867f2bfc1348af51166180457d430996060fa41f382690586267c57a855d0f2e18344588bb907be0fac184826915ea1574459892d15f6258441a855e8613032c2908afb12c2255c184839f013a164434b86868613106419084bb15dd018e031818c8197032c483426995fe23644b28aff11b22c0c1f383df07d60fb45368a3515f6258413483e707be0fac1f683e90fa22c02134caf50f2e1574300899d057e18844838269061218345478a930702049c17580990f82145c37b8ac906290c264cd873884d30f7c1f38af50aba1e5c4b08621120e0afc536826912c20f9c1ef83eb07da0fa4536859112e60c24315868f12221e34580426995de0cfc3068381024e0bac28d8b0107be0f9c31083890f2e0fac1f68a6d082e11f41c7873913421d840ba81810ef20a0c36382690a2e082401c807d004212e24d0c627045210a425c84f7008d259657d8b0115ee11ec57a86fd0aba1e5c414896107ce0f7c53684170e721ecc4b28713120e1d8c31341b1822e0b9c10081b10a8d21ce1c4838d08bd21c6285887110e60b9c1f8496595ea1bf42ae8797152a148432787ff0a9e10ec4b2447b87ce0f7c1f583ed07d21f44580431588f60c541ce4047808e00e219fc17b05aa0cfc4cd830f09de246437b499d933a2c024cfcb0308be2d4422b499d96060f9c1f4847d08be1ce4306899a8c031c1449687ff09d2137a222c591088a17622c7caef06420bea2afc7970e0a24b43ff858f09d218042ec8aef0abe145c07d8321012a03a24cdc17b05d126663dc850d0d850c1617e8b390609265e16a839e8cf31d8433c49958256264e22183809323049c29b4989820a2232483c57b08ba183448348d991b22bfa4c3c12b0a41236641b880315f61fac51885628443088407e88d8930b25cc3b746238a360bea223caef0b2225cc311844692cb07e43ff851112ca1812164c2c904521f2a4c1c92d0c0d19062898a630d89140e2818640898f131c154498182921b0a4bfc4f1040125f61a683a492f7210471e497996023df42428f7e92ef2bf47338aff117239a22dfc9511aae16fa4bacd83099925be0a484850e6d1a9e0c386a68a331d9c10a8af6848f2bec123811b176a14e21cfc71d0a32157c086839e92cf14841cf857a92cb13a457d495b824e04f24abcafd0fe224ca4a8cd4b0e1635323fccaf71aea36043fc493f8122144449f492f960624bc22a494f903a3c9a4a6ca45146d17fe0b285fe9293133c26049479276140457881cd003621724a2cd890426362a4a1c321012a0bfa181c321012a0c0a4a0c93b15de32743e482bc927f10ec37b468785860bea15ac93b056a1a1a49dcc6f013a31c249ccd691afa243a385c70b15f124de2898973112524d63d38e4892672bf44b0855d08ed24c6418883503f124be5b4845a925b1c1438381f8856b0ad406c87e7193924ae0b3816905d50c6e18d830b05fd24860b2816305d5247e1548d931b4d)))) (q (q (ReplayFast.packedGroup 6 0x86a123c6ff10b902f605e8afc821b0434123474790561d1a131c80504c506ee02180f50376013403344c1908a1302487caef12e6144c49b891108660c3a237caef101e11bc586481795de03d440b47b1996632c43d8810a920f0154175484f812a213c1de44af95da15543cf84ae89932bdc2b984c88147028c57a451f8f6a147a331c5710cc523b60af815d03e5128e25184c091c72d944a143d987b23cba46ecd9f05510d0616082eb06820e8a46cc5650cc5131e6c984c68443088457747578eae24e2467ce8f1d31230e06e84708fd31fa42a34815902a2bb2410c6fd1041224e3068382911f226c285889285c70b8c3cf488d85ce233a439c393097d21166ae84a283272bc41af83670323064c59081909083238c19f44299cba10a2372ca6d084e1b9439b47d7937626cc51b4601903a1802202c67f08091d5e3eb8d928cdf1f0c3ab44058c560e0a081ccb3020632c218fc393063e34da1c4ccb3196219bc085438387122d041c142378c1a10c210dc40508ce0c4410d82368a731fc444a853890431e5c1de47e795962c0a31bca89160518d657a855d0c6a18dc3efc8ed15e91f5e26c8d74863f343c18f8af08f63001430f4779990a2bb46878af115de326c3f38270874705741d14701844a039210acd751a1e2bc46c9890f0d7212c413842139b12362c0e98215042613421c2c3531e4d0dfe1c28b6906fd0b3e6428d0f0e020e4c00282ce8d7b394472988a70d791dc621488410f611d6e7228684822732cc0898cb084231e9c10847578cd6245a18fc39304e20c7c69a47499d663a0c45f8e99058a215c15c473b9b562472388cd3f067d1c066428aed1a1e2bc41c982710dde12c2345c2bb1a6d1a1672d84288cdf08bc30f45c789660e4a2dfc0450a51011e4b0804687b30f6479845199cbe177418485e91d0e17b474e85188b470e4c6b4456f8f7222f22a7c3930985150672d84291d0514de69a8d37039a08a436e45199042175a276ce9910ad0aa66d382a889af0e4c6b48d7c87b717b440e86850bad0f661ec83db03f5011e1878046899f0b9c3478201061e2eb43f884a8896f1ecc3ab42c99e5e0b2479844ad837a07e4287824088e715ec2bc821d0fbd09a63fb8a3d04d111be111827687d3218417543a383b2256a18ac46f06290e6e5498a8f161d0e3e17582fa81430284175414d947a2a5430484db0aa624c40a6438d83f20e062b785a2860f189c171cb85073109a632a89c08417134c27a414b95ea156c0a58284825f1bfc38081f8825b24a43f640e781ce2bba050c05501d202b401c408d85b603a202ec48904d100c61f383df07d202345788031071a2c0c1cd8af50aba2be42cb8aff1602017416188b305ae24b432582d50a421834439405d9602105c1f483eb006202741c68b0315f22bfc0468af107360f9c1ef812f025a082c3d9805d11b21b4c28582e280bb1c2c57a855d15e2135c0658aff0cf2028402e82d30745082e0468af100620fa41c6839b15f216642c88aff1602105409783df07ce2bd42ae812d0e163c7c06583d31e16327406c8d0d082e34842598501072638f412882390b7e0e7c6ae8d6b0b861d2419f8d6712ea172475d8f6b1aea24e42618d9f1cf236b46d3891d05520b1c3d48e490b9e0df41c084c1099e362435c877d15f6258441487390c4d04b60468af100620fa41f6838d16060e6c57c83eb15fe2c0420a812f082e165457a855d07ce0f7c3bc812d0dfa1ecc18380cb00c204ac325838f0a6e1ffc21d80a1100619bc461412d87ce0e340468af100620fa4581839b15f216445778aff1602105409783df15ea1de41e98f0b193a036468684171a4212cc280839304a208e42df839f1aba35ac2e18749067e359c4ba85c90b2a15747b58af71aea11f449c84c31b5a2474163812d1cf238f457f85991d7616542cb8af50f0a1c144968d9f0876200c6d3866f05521ea478f8e490b9e0df41c084c1099e1ae423981d2825b032c0308521071e192c105843b0efa04b457d447385ce1fa437443a38e162bd42ae852105d204ac4c9888c85ab2bd454a84b684bf362428c8d8a825f2bd42ae8a950cae04bc29040a18ebe1d94578855d122a02844b8896905aa1a2c549871f07aa097a1c6cacb15f10e0657f8e8f09aa12b2018c03105cb2b2c57c427d89da184c17241df8cd614ca0eec93f03f104c657f89730a8104b627988448063023457880310f3a2be2030c389070a18344c3403195ea0e344838b03011a2bc4018875b111e1f5c1f583df15e2223c38583e707d212ec5128aef072a26541824031811a2bc41ef83e715ea15741c6870b160609f457b8919074600c42218381071204ac02e8061025a04c40ef81dc87472c040468af115ea157413e8af712322bfc1c6870b07ce0f7c1f48a6d082a21cc30685210c96171c388899b0a9e0e8c239427d811a2bfc1ef83e7071a1c2c58183e916a2289457a8af104fa2364173855d01962c0c39d82c313361c7c19b8afa8e772bd42ae845f0c1a2374290864b0e21199e45188888b8f023c2e3438d871a2c02239caf109da1cec2ec8a27023626221c6caf50aba2c0c0468af107ce0f7c1f4866712321de4183812b070a0e3422a82c315fe11cc4b08afa8ccf2bd458183e707d22bdc23e82f905b20b0c57f847312c22bea312c14105d511ce0468af1082e) (q (ReplayFast.packedGroup 6 0x326c18f43e78a4a2eb421643a992ee2be215bc9ad15e90ace0ec82b685431834544899e83bb2bdc3d986fd0c7d031e57785130c8a11ac0de403183ba00c420b8b00806307741f381dd018e00c457640c7818e2c02148ca950259031e57f8afb0bd6031c0968af4818f127c0ee83a915f626ac3818415018e3aec57f8e8f07d6182457889211cf22be426a8d0f04a234846958af51aba02f42a98c87056a12cc19f8d670bf62bbc64e87c9012a10746cf84bf0eae0aa414885170a221f04175821f0cf607e2148cd5d15ea0a445658f6a852338f41d4862b0996343c12882391ad6348469582b509660cfc6b38d83099a1cec3d48e491cbe0e7c74e8eb30016170c16385d306fa177445f82c50752226c44a830f0fc2074c36e846d129238cc72286851d063a64757861906a617bc23887b31aea0a4427a85830b0e3c4c7948f3700760acc1508157096a3ccc71382ca8c5720a437b45fb905217ea304c5eb15fe1fdc27d84310fda249c578892115f22bfc3048aef012a0bfc2448aff12be18ac28b87c105d6076415b462b905226a437b84710f761eb41ce4609905217ea063c1dd082a26ac3818413080e127c57d83a907d617ac57c8aff15ea02f4304832d1596106423e8af115f22bfc22f887115de0c1418e83110fee28f422586970c56086406346098832122430487ed060a0bf4577809d0f72144c27e890506ed21c641485fb8f7225cc28985fa8e27144447a4703960221c44d58afb03ba127c57a8a95082a2bdc1d48aff0e060b040968af90f661bf431f830f0e2620b42c689a90dee087c4b489710a22142c1cc84cf05ce08044af8a11142a1fb43518b0f0aa61e3c0fc845d134e162a389ca9515fe04b457b87b30dfa18fc18789b510521c4a381c41507521c0c57c471393521bdc244850b0a2a0e62381caff152a04b457b87b315fe1bf431f8a95061e1c4c41687028e272bdc3d98aff0dfa18fc4da841905fa122430489a90aa61c4a096c55b02591c0e4d486f7108a26820e0c70303820e822a6c9290a9a1fb24dac09d13630254322487183ba00c4576471395ee1ecc57f87db0e1e19ac361871310e10b4675782d0935f1ea472449ad8aba1e5c0bd49ab959e2be231fcaf70cca1d8431f49a9861e1a3c28586f6934b2e2420649a18a160e624cec6fd0cf211724ccc4bf0ead02fe3bd85b1043a0cb405f4997843a19824c3c5b105cd1e1e0ec82f88f03076c17c47338dfa19e439946e583020b9a331c2b30541198657c86fd0f660ef20eec49f1e7e2bfc5368afb147a2be45678acb0cc6261c51b898d131e077424f8aff16022bec57c8663130e29b451e8a37084e0d344c6898f15ea2bdc2f5847d0fee29b43308a6d159e263c21380bd15da17ac5628ac90642025414d89430a2a26840a680cf0f0e1e044cb466195de0e040de87b903f2140c28686e508e218141cc82e7109614fc2ad82010f961ff425441dd9a1e2bd405e8c87056a12f473c84cb1c7a17ac6ba8f6b1d761fdc26a8a6d04a208e4005873903ba1ae437785c50e2235b43fc8d5d1ace35f46c98849058e174c6cf82a90f52198464382b5097a1c446b38d7d1b260aa47138e308cc33a3c33042b99d663abc45f82b8932f195418a848a818f2bb440780951272031c2c985be85ef0bdc100498790522bea460c8c105d5198e57a8a9515fe2bec51e87f715f22b24562899714da28dc4c6898f0cc61ce40ee86fd152a16c43b0877b0aa61e3c0fc883911320e741528aa1142e15820eec2e70a7e156c2a9830f03b918fe2068b890c7d230e493839c8cc7127c57f8b0115f628f457c899714da28dc4c6898f13322bd44c3898f131a2b3c21386fd0f6629b44ce866303f20a6c461498795de0e044c349a3904e0aa24d0c98f1286230c304855308c9230e04a83210fee28f44a18515029a230c294499d8dfa2a5456787830ef6053414d89428c3f32cc30f8cb093332bb42a887ff03f213a457a499790522bea4cac6d90db62c3a40acaef0ae625cc3db84ac89d32bb44b084e910291a665d686989327156c2b5854a93132dac22b48a195ea1c143cb88a0930f2bbc32282470b3e06f421d84650b1525e64c6858a92ef036415a8c9d190e25963cb84ba92b7036425949559c92254672f839e928f3a3c2c1485185d60a723a4cd351a6e1bbc0e68c9d0576001428989730ad216443dc88508cc3392472f83090bba1d221f4c09507d20bf2051caf50e0a028a324c98f0e1e19243308532914f1a1421488a709a6074c4a4493f85a20b123a4ce45073e1a1474e87488573186415c493b9c4e246249cc0c901860cb4304491d9d3e3aca468c86111a1246e37b80ff0cd1074669a81d11a6d246626284cb0d09245e18e867e91a72e142a34769925215122a8c5950aa11a2e3458d348dbb34d436e8d368e370afc3b445c995fa1c6c4cb42c78b920b1a2e6c91b058d17062e485cc879b246c2e642b3879a0aca184c3090b8121761848e88873f0c247434287850e0e7a11cc239073d21266d6891c867f350419f41b183622bf2023c04715f5163e04e858e8297052c57e4473850a11ca422c9530912258c4b0830115da0254469482190422be213ec27d15d9162e459858a9073023c49f479f81b61e7a053c0a7107102a604780a8801f003c42446ff866605841ff878c87470d0c1d1421b892a) (ReplayFast.packedGroup 6 0xb562a982d484fb1e5432b852e84ef214c137c55b0e6506ce3218afa835b1b4c298400980122b2c581414b95120e62004cacf001100f6493803c80b3192c1c6400995960cec0d68b0100b209bc57782791386250c04a831b062228d420f892b07ee289457f832100b600243ca8af480130fe40a58af7001209f4231846e835b06b4576879d04f2270c51a8a2500b22bbc190809d0fde0a2457d84f3066e14a43f5842b0ffd052e57a86fd0f66107c13c892b07ee0fe4144831115f62bbc19080950a2a0b0c02d8af5030206cc494855b0296183413e8af70c9a15ac3b1840d0a9625bc07d83b504ee08b4237427d95de025423e80e90b0202b40ec85d505d506ce57d830f0a7619c40d9426f84f2016457789c306420bec04e826515ea186c57d4059959601620d6cafb0c362bd202cc33b00b101ae57b88550991016613c89c315f62914144827d15ea1e5413c89c305122bfc57d8a4500b228d45628a31159206b403582bf125609bc4e8820509d60bac29581d9072d01ae4e18059146a2b145188ac9035a267c13c841f088201ac1e18b0088830fdc1af820684fb2bb43ce859112c213cc13e844107f6080451a876a872f04ac090426f8fd609bc2b1418195ea1944297818108b906b657a827915f629140d6892b15fe0afc57b86fd0f6a1e5425589d10b3e0ef20d6caf515ee1e5413c828915f6291420c848916020e5c57a8af70dfa1ed457f83810f2a02742cf8675062606b430686b5092212020d6caff15ee15cc57d845f0f8e0b7c39a8543035a1c3413584a689572bec3f588030ac5124605c84838ca22672240cafb03820e643f587c4835720141d7405995ea120451889c305862bec5228aff116e22cc57a879500d6016457f89c304f20a2445982c315f6291457a8795072e2bfc2b98af50dfa270c57d8279083212243ca809d037a19d446d864b0626117408a899d0e7e1fc40d58a350d05016657b80591601120657685910c362bea1e1c00f0f0205a202cc279001e1e1c3c0809903e605a402c43978dfa1ed41de437189f22e3c1e142e5847a2c32170cb010286206212ac8050a8501ae0358acb1605094e11282e0807b248c17384f10079089e12a82528013120c113800880d709e419d849d00d509be40288fa82cf117429781150dc904765808f1f07a61d42054c5470e4a0e82035cacf0b122bec522806b15f625842798a350a5101ae5768aff015228c4576806b04ca2bbc0008afb15fe2bd408e864b0e8e0e3208ec06500022bec1448af50f2a14ac275892d08ba1bac290849103f214cc47d800115ea24b4035826515de2bdc39f8480815304745778af50b12107c172864b015224ac1fb8361040e28c440440a995ea0b943258aff083e099420c848901522bd4150864b0ca22bec2c4841f159628d44cf837107ee059c13740a994622bec57f858915ee1bf43da8573015222cc4188563072e201417683650f8d0dd638288c8823b2bec1448af50f2a162420f826512860b0c495831307ee0dd4255865111a613c4226811d0a5912ae49582c315ea1e5408a852b095617541758721138e2bda469c39905ce234a390caf50dfa267422e80db0f3e1c841cc49c783b20482404cafb15fe0b0c3ca8af70dfa1ed4404859f0779202657b86fd070224c41c68563100a20241d582ed02921322137c0990cea0c4c137863905ae0e621b2c365075d0b9657d828915fe2bd43ca8589083e045429584eb05ca0b0c49583f706c227444188a3115ea158c10387fb133a2bda172ca3115ea1e54144852f022a271c172870b0e120a7458042e595ea2bfc3ca845d0302274c04c82e50f0e2c024e9caf505422bec20f867506260e6445a899f06ca081a4e3cafb15ea1e54144852b09d6045457f858915ee1bf44ce845d138e035406d8aff15ee15cc20c8489043e14cc04c873f0cea06ac2a18313146a129a4e3c0a905ae20c44e349d185860e041c6821f05d6026402cc0590bcd271e3fd8562871b0b5c1c640a9837a1e5437e8573109e02a433a81f9062609ba375c06b04ca2bbc57f8af50c1a2a24150845f05da1202356c6fd0f6a0ef20b4c169138d1a0e3568afa86631bac15240f981f20cc201ec03d0899099613c868284ab095413249cf8e160ef2240c279093a0cec144841906422bdc2448aff0ae6150c26487b50e1a2bec2c48a45072e273c0aa89d110fa1ff4240820093a31a4c3df85308cfb09bc23243978a4a2bec57f83970e1a0274173867509e219f4189852c939f2bec3a382d6939b1cec4aa49cb88fa0ec24e4cd670fc60aa2126c7b50499216657780f310b104e6580813907721cda311c3210c45271e0b381f2938b016c190889d056126666ae8d6713322bd24e1c49f15962c0a4dfcd93109126f633d8c8692ab1e9c4aa49bb8172195439949b9947a20a451b44e995da165c27448158b222082099caef0f6a2052070c13301c211924dbc0450c0926b65768c8712811cf600b873c92672ee4499473d802a006439e49ab87ca0f2a4d3ce5f06110ae674c82b89343252426c8af492ef132c71448c5918a14a2105ce3d0996082a340c89f0d0124163ff882090e319ac16b482786160c74180471b861619fa381c2a90dc7359c413467b95f620a4023462b90062612304c2e70dc60a922fdc2750e3513d620e84c2899b159c206431f95de))) (q (ReplayFast.packedGroup 6 0x2543dc8af503b20ef44038997093e1e643c78ac901ae144c01482eb05e2010457f80c30ae62762014c1db03b21be457d81e715da0254112847d0e16267c41380290c1a144c4168aed012a2bd4112814300da2bfc2b989730dee13f4122806f0926021c0448425034e0674078823d05de2c34062808b08e500a62d280410052082411a897315fd08d628984fd0ae62bfa104caed012a030c17780f081af079c112814303b211f443083e905d60c441858afb083220a4244832101ae0c943b7883f100a0e7412289d7046a021c0ce82e4810b27241048d8b04be1df412c8083084e016c37c8321036a272c1588085036d020e57f891315da020c289886115f620b425c408395ea097c0ec85a505d62bfc4b986670ffa09140e9893b0106092441686f315f5199e225898484b32bd412f8945122620143b585a504ba096457f893b05b606dc0fd89730a26010c026866700cd1dae430827b15f620b43b5436b86c20dac0c849d992e613f2239c32d08e5275e23e81f50749080e24282028a331e9c2e98e4906fa14624eac335160127266ba8d5d1b3e2722470c70b11ba2bd442083a891bb275446e4505993a141406c88e093ab169437149d39a561c423f1caf71aea078c3f149d1990e18824e3cd9f0e7526ee0fb81e51aea1f8e6c487e2933326646cf82a88dd32bf41d0869f0dd1219e57780f710cd1c6e188871a917b0b844048245029229b445e439192e60e441c649a595f21ee40cb48d795f613cc46b499d95f21ed41de49939b02365a4c8ca13142e2c3a3adce3d09961d6a4c4cd351a6e1b843738b0e92ff298c45e45d98aba1762101c149040613224b2cacb16051c3657b87b50ae61c32428c8511605203e32b86ae8f47251426881d286ab25841aa47778fd624b21baca4d0cae1e8a198c37515e90c5e18b8330878b08041738956877f2bc43ca877685ab2bd43ca82d481ef03dc1df83c5101d0bde48882f692c707e43ed8712857734dc69a8d891b16097c3be82ba928f195c295413b82760eb2131ce450d0a098c729494384be24ea126caef12e6093249dc4d903a62bdc001894503f51cbe578897f0e5d014633c82e713260802019c03300a20822482cacf15f123d6192880e8dc72bd46ae86e291b71c2c384829c91b32bdc33587b30cf215fa469caff0ffa150a1f3c3e715fd1cbe57887530e5d223616b888c919f193434748a7850209fc453858c9193294452f86a28e7f236c325873f08b9229e09f833c914b0a0443048a38c1a29f422f433d83e60cf44c846f391361bca380cafb12a623121e8c97307a11ba629f86e9065a030237dcb0108fa0cd441e45e58fb61bea2ebce831d3e17942f485ed0e02175a131c685114e228c7284227928e3ac2032c065044e098a34ccaff0ad624a455388b50d32229241bc83712f1116e581898908b5217e3f8885e8f431ecc0cb455795f6155c29d471f82c21e3227fc2b509fd1886310827115e112162428b008c0b035406887c90c3e2bba2acc5910ab2258430884f30f3a17622e4c1f90a1a1812143c2871a6a08e41288d0f1a1a2d3469b403d807a2bc20a6c14d15f914b638f85c888f7234c57e40bf8f4202fa0b4c1690a5910d623d84348a6302e4298418183022bc20d9c1b315e122ae4828af88cfb2ef433e48a981b626ea427c99d15e9206604e884e84d32a54134418782ee061a126c24d15dd20564b28af88f031e0458147878f0e2c0a2a6c54d15f904b60968afc85230a4457e4813916e236234acacf15f115f62be8af68aff2bdc4d2857e86e30dc4577460184f61a522fdc3490bf5154645b8550870322dc1c0432786260c9a0e6c019002a07322a4cb01066a081a099c13303f101be036806f074913e67858600892f152427c418b83162bc2176c2ed092d171e49d8afa89ff13fc2e343cf8b120f3a404cb01075e2d1c1d5428986760a221fecaf1148a13cc1fe47ef95e229143f7446995de14342cf846889bb137457a47ef8c961e8a3eacaef0642016c40944b994c612e23b5c30f0f35155e5bb852689bb155c26e4757906a23d23a8c51114c60dda111c81515f103f611180fd04791c863908b008e8b0cd458047358dee037433444fd89fa03ec307434f869e07ca393c74509151c964e18af88e43096c47d47019e6e3c9c40e88bf119e3ad216ac2d515e9171e6908af11a1a14042e346eb85da2a9c22a4441960211040fd4435886a0aa2195c3ff06551b963d687bb0549118e12281490d5109ae23188a904d51ad66b387f91b061c9a355c09d05f51a7e4b18afa895b10ec25646919d3222fc757881d0c323c9c7888f37023a190e25a851c8c7b04ac10e80450d3e063221ac2b50b7a34ac3888d69086a1d5c57a461b8b6e14722c5c9630381159632786aa8ac71f6c2c54531819a13bc22244a39aea128a03fcaef00fe1c020c8c19115e114b60f9858d0ba914a65778c9d0f92157a105ce270415147601d81571386198a27cc5650a390c4e18987d4839b073457885008957052440283a4894f24c405381f889233c7c7898f231e7200ec3318157023a12d2240caff0e1a1a42231c6a3115609aa220c35104b60eba215caed12c213cc2aa4265893a0992210cafb10521082176c2ed15fd107e175862287f30df42ee43c3845a0a4a1cbc161036e06d20c3c187134a18f219bc09905f9) (q (ReplayFast.packedGroup 6 0x2bd2000cc9d059e18842598cb30036040c690815f15ea23743cb882100021ffc2d380f1096200140fd815b0167079c37140858f92017c0148d0f15e2021464382b51082266457c827114c6327457a80eb040a057c0594151856a12ca075c085190e0ad4420899915e21f246878271193a367c154808f13aa238422586e301d625cc57f40eb8a26298c47789d6810b2bd40148af11a1e1c2c042815f1a422be41d484b30f2e21043308aff15fa26642d685b90b6a0e4c377872b01d60142042c05f010a02e405b850b08962bec25c8afe810b2384000870b15f21ecc3cb83bd089622ac2d685b90b6a16cc57f80f115fa021402840f18e1620ba047c029011e327406c88411332068c6878d2109660b3c3e4841d15f20e4c3958af50f2e2bc415d89c90cc216d42dc85ad0dde2bf457f805101d7112c04240c581d6151a047ca6d00be00a46878af10e16031401481a300be2be45788a6d13aa343c3858d210d2a2bd41d48841096626641c982bb1392023c416815115f50316470820502be348457c8af507522104259899907260aec4e480b395fe031457e405f8e162bd402f88410751017e059805f159e2be202fc09515ea1c2c01483a91b3e0aa43718d5d1ace26ec0ed89990166017c4ea8d0f15e20c8437c8afb02e20c840ed847d00be057c02d8427044a022c2d280f1092a126412e80f7076105c669084b3072634d4377872b02e205cc0be8afd089e0b0c28a8aff073203ac23d417d893e1062059cd5d15ea367c1548af91a1e2bc43858aed190a1e5c15a884113321b8c6b389bb102a327413882cf196632c400d8103096618cc3d18d211392016c11287b3012e0c84072402980522bd2049c57300d325cc307402980520ad464380d9193a1c2c57c85910f2e0ef43dc40578f2e157454a88a88053343c578884113322be40148d2109660e4c57a82bb139202cc64e82cf0f9210740348057105a2be43958af50576272464e89990f9210743d986ef104216b42dc85b515fa02140288afe80af1cac37780930f8208143d98aff15fa1574173882100ae16b42dc866b00a21ffc16b87e880d3210457c89991a1e00a469084b307262bd40598c9d059e1f2420e8af10576272400988dd00d209d424f87b305d6163c41040699082237457c89991a1e00a469084b307262bd40598c9d059e1f2420e8af1057627240098a6313aa01a2042c53915f501a669a8d370dce1b840eb81d10e561bbc56782eb15f6061457d87b300021e5c0348acb02fa02144e7417d959e02543cb870b0436270c5628ac9104e101423c845f15fa18342ae817c830b2bfc10d849f012a10644138489064a2c3457e806d0d321a5a0bec8bb0fbe24f44ab40b390822be44cc8d0f00523484259839315e22bd415d89c914c627543858905016620b40be882d0e1609ec0a88afa82fb237413a815115f502ce57c8af505762724009808f11ba127c102851b0e561bbc69a8aff03360b0c57e817d040a0c84059417d85fe0c4c062805515f600e41cc847b030a05f4075419b95fe081431180b282a307340a8897315fd05463d9897f0a2620fc3b788ad09262014114856705be2042075c58905a503161c085130cde0312059c0b315f5023e38582bf15fe127c047881515d9023e18283130e561bbc20c809506422bec05982fb0912167c2b987b30a1a183c047809106ee1f6c26f87fd0dee0cbc423867907ae054430a847705be228a06bc381018b10ec1c840b38a2610441bb880308d60e3457e4013801a004c46e4029908200a46cf86e3055102be13f828111b9022e37c8601071d022616f83a4810f20a44d440858b2e1654457406d90521a3a014c84113322bc43a0839315f2298c4ea8d0f0e1611f40a1822515ea35746cf8d67055226ec0148797102a327456780850e16210457a8029102a367c1548d5d1ace26ec1128af114c6275404a808700da069c12780af016606740ca406d844a367c1548d5d1ace26ec3858af5102a01b404a848900de20140448225028611f407980d3036a06dc03b408981de145c2258886810f1c2c57a881501ca03ac0cd80b3015e0652042cc850c4232cc658801b020618b431987a313921ecc410849f0b5216ac2d3859b010e2be457a87970e16006c0818cb3196218cc3d189c90f66166c40a8d9f055235746b389bb044a069c0728af50036040c6598cb10c661e8c4e481e7010a00140ad81fa810b1c2c57c8af515fe32cc00d8103196218cc3d189c90f6620842d38797096220bc45588030109021e04380d3036a06dc03b408795ea208411281d90e160394282851700b6169417580010d5622ac416882f035102163858af915ea2bfc24484270c6618b43cb8afb10521a3c44886b9113227245628ac90c6a2bf2037c70b15ea089440a809500de069c18c406f849e03d40798351139501b602d832101cd00a66cf82a9108235746b389bb15ea08940a181d903b611f44cc8af10e820e4c57c8a6313aa343c5768c871282021457687b903b2076c23e8af1005217c42f9806d03ce0254112814303b2076c23e8af1105a1be444388050436056c12289d7081e0edc21281a7033a01bc16d8219122e03c2037c3b5012a1cf41a880f301fa2c3418e80f080db21842d282eb000206f433586cd037e01b422588ee80db2bc4468836b024900a6576870b0d2a) (ReplayFast.packedGroup 6 0x36541544287850e35aa1f9c2871ad9002e143800a847308e46b543ef847235b21f4c23900150f8e31084be87c3188426143d78c4235a215ac2b509790ec615a85bc81b3036425e43a98e1e1cfa194c0d106510e4e0b088a683531c7429640c181822bb2075c0eb160504be09781a8871f02d42f2438993062be21bdc70511b10dae0de85c883a3074457e408f827e023a1aacacf15f1089e1aa8afa82bb0574113417f95962be203ac56b02fd019603a8064830f061c57b436590561c4a0c2c0b903090d86581834101d50cf621982f6867329b410341b592c22bc41fe84f303690cbe16c839886531d4c32886ae863f2bc43ca894685df34ac138871085cb357433942cf8b860b3a169c73b0b990b3e08985cc8563298c24342ad90760ab2157c0d90b790ab6287841a85272bdc6b984d9132509c612f81cd0dea1e8a12ccaef193a1f24153425785fe099c57f424995f208f63da8222846b007400f8019090a1102042cb0106660212113c13f067107a623681e88417082c57d42159e16178c2f4869d09f108261f98afe83df242c578407f95de0c8403f41ed81fe20020f5c3ff0bfe0fda02ac05501d1001e3d6800683d32684251407f95de016c03f41e78b0a20320f0c5ff0679013602680ee83af2bbc0de851e83a32a5447541cb86a63c7c79389c30921063673d8585044d05fe2ad87631252152a086c3650491030657d84ef021a1552058c7710d09028e57d889b123500b657d87f707c60fd41f7828104fe289451a84a115ea028c10e802d01462bd406080a315f60f8c1fa8a31144a28d405840c195da1e5c57c402d8cd214ec2ab869f15da011457c8acb0f2a2c0c578818d06f6049c2c6809905d6030401684568163225c0e58af5152a1fdc57c8ac90f1e05fc2ad872301620c3a0bfcaff12f22bd454a8ac9173e1e0c0e886550c9e18f4187881303f2137a058c9911381028e57a8a9515f61fdc51a817f03ae2be43c580b10caa2bfc0518979113624b417384df109611da0ebc17f15ea2a5457d857b01462be40cecac9158a0c520bfcaf5152a2bec518855b033a2be45648ac501460c54187848b02fe09a20cecaf50e2e2be4058caf504f22bec1fa83ef050228945168a3509422b245628aff12f224b40c580b10e69028e57a819d15ea028c2ad8553146a289457d84a103ce2c0c5188a2d03c209a40eb8afe814728d45128afb0fee2be457a8a95145a028c0ce817b04f22bec57f873505ae1ce4173853e833b28d45128279145a2bfc4bc87350339079e5658af881632bd418a80b083c32bd42ad855316062a543538aff03af2bec3fb853b0cd209e414089790dee1cd407f81f900da087c175884481632bd454a848b01622c020e8caf50af214843cc8314837f196458141b58f2e157422241a983f2192c0ef41a7931a2bd4232892d05a9068e342842912f6134a0d0c32908460a4a0cfcb0104ba23ea0cec92d15f1001e0f781ed03d607a43688791000d066e385881515e9065647e8b9710d5062e5788a4d09d614aa0c2c0db0e2905f616188b508ad05e657d896111ad05ce256843b0c5505c646a8afa80d3144c03441299a4214044e941138d6a1cea088caf5152a022a078c3130ce903ae2d2829c8167101c2098b0c81631c2c38486fd16062bdc1598850815b0ccc1f040a5843e24c204bc4ff0985023e0a482ad0d85022e57a87070c2d0216580825b076e2022008c5cf0ba225ec724400f855e2bba000caf50002326c06c884113321de45778d0f0e16025c0008c9b01b221044cc8af90ef2343c5788085190e0c7c2598d2101161804045800119360364420801311ba004437c80011936036442088dd011e0afc0008c9b01b221044cc87791a1e2bc457c8085190e09c465880ad001d023e6878af113322be43bc8085190e09c4045808f19621a5424f8675014a003a04bcaf71392244c4a288150f622742047c0011936036442082bf11b9003e0008c9b01b221044cc8af915e21de404b89970116343c0428c87063e12cc6908271011e003c58040978116000464d80d91a1e21044cc8af115f2004c3bc8085190e0c7c2598d2104e232c4577809d0b42180446e82eb04ea025c05680b1011e003c5804097893e19d2047c01b15e2092c08581b7025206540c5819f06c2367c29a80b30551022e57d800119360364420899915de343c57889d515f21de40428c87063e12cc69082710116191457f408b9052298c2898cb31962044408986050f721c2c2ce85db0b3e177c1bb883f112a0c3c249821b071219943ae86cd081a05e40fa808b090a20144be8b01024a109412b408b8d52200c57f408595de1ee4111406b8cd601aa041c89d00cd01be6ae86b480bf0c8404a808a805307c40fb80e480032c040008af71b3e0aa46ae8af5011e017c01489d51a1e2bc438583a9108226644e48d671b12362c48989450576097c3f181e10efa0e4c2598d2102be23740378a6315ea362c6c4877d08fa1c2c40a808304b22bb2037caf50e160ea468784b31a4226b457b8d5d15ea1c2c57c83a91082359c57f8c9d14c606846ba8d7d13761e5c04b86bf010a3214073844b00de1224477409794c60684385809701ca12240438afa810b343c310821502061342000c0291a1e2bc40428aed190a0ad4420899915f21ecc6cf82a9000202143858aed102a))))) (q (q (q (ReplayFast.packedGroup 6 0x343c16a880a82b31c3446741258ec61332084c8bf1ed60f6a082cc8715da0af431f87b080e301c40db403195f600c458041018dfa206207fc5ed039502ee18784a8809b04240f3403195da2bfc0268af708fa2bf454a8031066a040457b847d066a0a7c14887f7152a28f407f882901762bdc0a182530d8226e41c986fe81772bbc01c87050c9e21fc4e0817707760ce405d410195e2195c24c83bb05c2081c53689b881ff057419a860115962142018cafd009a2bdc23e8aff069a262c14f845508b226cc1b4837900fe081c01884bf0681038e0c5846501bf154c02589250e6501361238aff15fa2a5406f86fd009a113c06e80e309bd039637e87b509a22df432e824310f2123206fc0df15fa2a5437e804c81bf119406e80e309bd01362a985b1009901fe57887950316069a030c88310de21f406783f10cd2237c07f8986809b20a454a8aff147a22dc2a6804b061e0b9c07f86688097154c45b87ec807320dc2e84035850216ba019c2d90ad60b7a017c02f15f62bfc219402f9602050c23e802f0dfa1afc3cb8517066a103c57d80350bca07dc0ed81f1013a164407780e515de0c8457f83bd0d8223e457e855d12c2012c15f834108860bd447681250b5e00e40248351067e00ca025cafd0642122419a85d70d2e267c3b0876308ce01b447a81ec806b2bec580833508fa00bc37e87970a2e2bf42ae896105b200d404e859115de089457f829f077a2b2c3cf83a310a20adc45d815f000607b402687c106a220b431a4035805e1afc410403382021552017cafb15fe10cc5808af702860cd423e8afb020a164464e82af07d2145c04e8aef044a00cc74785991d762bfc6ba803503b607646cf8d5d0472170c57e8e790aba258426a882909960ef471383cd11f23dac03081d903b60cd4577822508fa109c0cf883d005e01fc476804b0881018671e85d306fa018416184430f3e04941db839712863cfc4c989cd042901862c88c9d055e0fa46ae82390b86389c1e685d306fa3dac57b814315fe13542ae8f0b066a11f420783d30b323aec5778d751e3e1e5c150899f08ce01842c68f3f0a32036468784f3148a0cc411387fe80c33aec37f86ab1e7e0c74192821501be13e201acb01066a2bec28b8105013a164457b814308fa2bbc112803315fe165c3cb8afd0aba258416c829f0f5604b421887eb0ffe24b4394864702b2189c001803506a229b420b89ab00c104960928065070513e64a8899309f10ef63cb8af107fa1fbc52285cf09c1041657d83bd0f2e1afc57b85e516022bf44b0810512c21574384847d066a24bc22c8aff058608dc31087eb040a24b21dec7970d7e0ef231ac9610aba11f414f82d907321eac08484ef0ee60182310c96108fa157419a892f06820a7c16c83fd05d1185e1a0892e8c2b21cc15441a383463a0a307cd2b09791826351857e8be7087c37c45f18c020d0228cc49308461cec28c44c39b12130c6c545e58e160ef2297c6b70a5d0a2613c849d0511177e5778095009901fe577851b00fe07ca2edc8a1056e223204fcafd12c2162449987aa805f2bbc19086f9013e00ba270c59715fa25843ff82d70fd611ea127c95d112e1382017c02f01c9052e57e88b5029501f609c844080672bbc57b807d0066093a1e1c479064a0f0a1cfc9af073d09c648f8271055116ce6ba85b315ed1766718850c8b6b38c42da45d7866a0a842bd45d18a1e0e322e7c10701fe11322e6c55103f117262d188728b7b2bc432b835a8b7305fc58145b5842a1436209850c8b67357433985b28b0b25842c243f59aea35f457b89bf07ea09c46ae854e8b670aa4138891e8b5739ec2eb451f9c6222fc209851e820b041407f858486870d0c474404d95de01f4079824e802f006400b8aef05b6025402644f79a42112c2af84f68b532bfc74784d51d323acc757893e873f1f741cf408596021054042425384a62bda0a5c14b15f916561498d5f0d69101671884048b0b1e5c2ec4567945e28842704197813a065a2b1caf515f629141c5830d040219e4328845d0f2a2be22abc58d0dfd152e578879500f514fe04e82fc82430c4c17f400d801a169409045399c6613120f3c0ff0a4d06360f3818c874f2c041d38b6b07550cf61f0854f00361a2a007caef0a260cf400745359b3e1cea296c2b50252343a295c50112b6153a225cd210895147e7598e9d0a1b25441cf850592f6391227fcaef0642205a27cc73b126913de2d187cf07ad134e15a8d66867f13dc57d42b5856a1c4419f88f702a1134657f8573090d0aa66ae8af5123e0aa426c8d750a9d130e3f987750efe227c58744bf840a069a25ec7110fb20362259c54f0fb20f821a3c34704ba1f32256cb01082a2022251caff0ad21da224cca4d0d75125649389950c110c7e5788a4d063d09f613e8af089270fbc3fc448795fe25cc2a1447382a2153a18fc4eb063d11ae340867886170c2c2374397882e0e5a22bcd7d137d113e2b181f881b30364388833f11ee256a225c2af1a560cfc09484459a1e256a219cafd0fee2a5449980bc88530abc1d88425993a08f464342cf888e0b3a169c3e907de170c14982d288470fa41f785c30ff20b4a153c2af054d0e7e730839e883b398442e43099cc20c2220dce5f10b900463d4801088271ea472544078f4e0042202c7a71c950fd66ca88488553) (q (ReplayFast.packedGroup 6 0x256c2128150802f005c57f407f8446321a00bc095013a04041268797002d015e577857306e1013606e849f15fa013403f8afa809b2bfc57e8acb01be22e4580805701ba01342138af1147e1e5432b811501c62bea03fcaf10cae01fa071ca950cae152414887cb0931037e06e8b0100ae013421383350a920da44cf4057959e2bf457b804d16022bfc06e805711720b040718ac9158a2bc43ca8a3f0cae045454a8af704de1bf413e80dd066a037c57787b503162bdc3da857315e21e5408a83bb0306071c42981c505ce06bc4b581670859062e4e087f5040219e40b7857e81c72bec54a8af1147e1e5432b811501c5059e4b7822c81bf2bc43ca8a3f0cae045454a826f0dfa206413e832115f6062c3fb80df0932060c429847b035e14542f984a680af2bc43ca8a3f0cae045454a826f0dfa20640788afb03161fdc06f84651382214c0e188290d05013602680dd066a2c02026caff15e22bf402688f1106e24b42758afa809b2bc451f827d0cae01344c785330d650136006805715fa0134578865700fe2bea026ca9516022bc451f86570f2a037416a836f08761fd40268a3680af2bf454a8af715e228fc3ca8657022a23c457f81670aba172c02b81cb0e65059e5788795147e195c08a8afd15ee2a541378ac9158a1f4c37e827d15fe039453187b30d661b543a9857f045a1ff423589691111057e57d8e2704850036006849d01b9050e379868e8177168429f402d92e60dda006c0dd0676003405d86ff16010036006802c80e30d0403840bb81ba0cec57d8afd005a2c0420b8549001a02ec49583630f1902ee5788a4d0f2a195c08a8b01082e0c644028a950a921fdc57f88db0c1606040b3836f0f9602ea006cb01082e11f40a18603050209fc1b982eb02be00321b9cb01082e152423e836908c10dbe08a860b0302080213bc9290ab60a440e888b901e100b60168afd00122bc414480dc8237046c349866883970b9c0e5402d9602128413b8afd005a1bfa1aec4d51cf20df412985e315f6389c718875b036d09de57d84a115ee2bfc57887950cae29342de8a35145a28c407281150dee225457e8a9504ee1262137c0d504dd08b657b86fd0c11068623c822d03410d66550864c86a715c4291434d9e3e389c1e98f6b1e16168c4d18e310eb63a0c74f8eb3117e20747938f370a3a12d408e8f110c323abc7478e9881271424309809286732bdc6b984d908ad0cce1be8f6b04a63a3c10a43258c2e2c0a17ac6f714c50b362658e3d126a269c78f83d31e163dac718875b03ca16ac26a8e8f04290ae64df84d907e909a61be8253042907861c583c8808f2bec2ac804683271e5c134407186662bc40b081430b4a1d540f08071032509a62ae89610a61098e00585c31aba0a1a129ce2715f638f42658954819702e437e8795079202dc06a855b0ec6213c06586a1079d090e718875a83971fd423b4103923e157c08181cb042509064d185d8840f0dcc1ac845e83ef0dcc1ac845883cf0af425941e58836141420e41cb996618cc658418d95f613cc5228829044e24b457d84f3148a20a43ca855d0cd206742eb4187932a1b320c2c1bd133902e63ca80b901b6120a077ce3d135e03ba0afc35d06dd03fe0de8240816338cc72280b081f7362c0c28d88802f005c06e404b95fa0b9c02540ef92a225dc2ec40e5802e03765658b0280ef343c0a8406f8b46367c4d14017802e2bc451f87950cae14ba030c3ef00de271a01cc7fb040200d60c3826880632b14564826a802f2bf457f8b0100622a5401a8b51002e143c01c83810c9e263c57d8a3d0fee0cd44e083bb05c2081c53686a4809b270453683bb040d005e64383b1006200d46ae82391b3e2c040a181d903b62d4457f84d5159e2bb428b8aef193a096404a822500be12f474785df0d8238f416786b5138e2bec7138a3d1052132c19a8407126a028c4d385dd002e2bec4148a3d01462bbc41b8a950e16145c0fb802901de122407d80750d1e195432487610b6204440fc80dd0e6a231443188df119a0fc200bc017139238c47228685009a105c03b8396809b3aec79f8acb1ed606dc73c40179b12084c0f28016806b2a5457f8b0100621c2c57b8afb147a20a43fb80350072193c4c7864911ca0cd44e08149077601341e5802d0dfd00d673c8aed00622b3c57f8af715de3a3c26a8afb0996321c1d883e91ae613642e28e2704b2327425e83ef00de17044e38407039600d41328e3d126a269c2ee89511d3a3acc75d88bf058a2b2c7b588371e3e1c2c6ae815f1ace35f42638e311c8a1a147418e991d5e18641a98f270bee12442c385830416367c4a4404d95ee29b444283ad090a039201ac51715da2b3c0e5803500622bfc57b8e8f190e0ec41f48d7309b217147138259193a12f41f7806f0b82271c2038afb147a20a43fb804d15963dac41b84d5152a3aec78f870b057e0b0c73c806111ba0a441be8e3d1b3e057c71885d90fc217744a482631d3a082c7418eb30b0616a40c688bf059a161c07f41cb9cf22bb4567803115fe2bec7138c870762096464e84bd1e7e2b2c7b5883709aa3a3c64383b107d235cc57b84d90b8a0fbc03785c1138e101c1be85dd1d761c2c6ae815f1ace35f42638e31036e24646cf8948836f3a3c2868e831d3a16a415c415f9aba2bb457787c9193a35cc57b8c8707c2) (ReplayFast.packedGroup 6 0xabc1f48af709b217141e68e7915fe13545788d0d0012036479f83ef05261cec203837d042a028c2ec40a585822c0419a83ff0e3e105c0458393027e110c22483a500ca0d0a051c9a31aba359a045c3ff0b1a1c7a044cb01066a1f4c565869715de02544138d9f0112086c045832100b60684213841908de06e41d98403051a10f2045cd9f1ae6327415783e915ee13642e28e27079a0034044821b0e822c0419a87d315961a5c5778095104e20a41e98f1f1cf21bf457f8afd09aa3aec7858e3d0996174c1be80a51b3e02243e98829001a2c0419a8e7915962bdc37e8afd15fe29140458f3f07fe28b405180b901962114036838b00ea232c17687e4814b343c03f83ef05261cec12983330bc63cfc2f483ff144a28c45168161082e17b405183c3069a06e44d681910f2e04ac0ee866103be1382045c4d51d7635cc64e82af07d22bdc26c85c51c4e0f342658e3d0ba60df47b58d5d04720a4c39d82531d1e0852044c00d0fa62b2c73c8f6b193a0abc57f8afd09aa3aec5788d0d01b20fbc16982930e76389c203837d0112002479f8d5d1ace268c74785b481132bfc0068afd09aa2b2c5808c9d1a1a036415783ef05261cec73c82d31c4e101c1be825307a63c7c7858ebb0bc617a42f68f6b1d1e3a7475988bf103a3c9c79b851d096a047478886191d5e3a64741875b1c62268c6ae8d6680af3dac75d8e8f042901360ff81f108b100e63798158806b200c3e24031854e1c4200bc8e3060500360068aff15f610ca006c0dd093e2b2c06e8b0101160034026860101c6169423e8324801b037424f8017166a2bfc57b80890ae62bec57e8acf0702003437e87f7147a2c040458427009a180454a80dd01ca00c401a88351262119410f864f0a660bac4e0814902e60bec1dd848904aa0e9a01acafb159e2cd413b831315ee15cc3da83810dfa1fdc51e8a9501ba05c431d853b006a2ee4459868708ee122413387b7024603842b28649091e270201acaf70ae61ed43fb8a3d0b161c343fb8a3d09b6162c47f89030c921edc253401781ba127c01a808915f62bfc57e8acf07020034026808b0c0203740728039002e2bda01cc2fd014a2bdc2b987b515f62b3c1c086fd147a037417f82fd04ee095c24488b905d6167c02b821f071a119408d8039094d029605282ea81130374577849f006100d606e849f0063022c1908095001a2bdc37e8afd15f61fdc51e804d0c022a545808aff01ba14540188acf08321a1c01a82eb086216fc10f8553126100d604a832115f614543fb8a3d084e180454a84190d0e0bac218821f0aa624c40a6853b045e1dec4e2821d04b60b72018c09506422bec28a87f7147a08ec17f88b9106616fc05f81c0801b2bdc06e849f002e2bfc06e8afb15ee20b40b38afd093e1fdc51e804d01161804580800d15f620b457b87f7147a0c4c17982f10a7600c457b85730f6a1bf406e857f02e615d2006c00d008a16fc4af882d15f628f43348aff0ae61ed456783810dfa2c0421380dd01ca19d445c82c105d60d2c10f813f006a20141d282df159209aa01ac0a701fe129a006c00d15f62bfc57e8167159e0e044168af70dfa1fdc580808b084e01343008a9501ba1f4c562867511720b04175834b043e04fc01a898d08ca06140de8503043a043c4c386e8806b2bec57b85730f6a20b437e87f7147a2a5406e8035038225644168af70dfa28f451b8b01052e23240444173866a25bc1b487c682cf003457d8a3d15fa20b40b380450e023aec02687f70b7e257c3348c8707620fa457b84d91ae61714713874104b21c441f782930b822bbc3e48c9d15fe2b2c7b586fd09aa3cfc3e98ac90a6a09ac73c8d9f080e3a3c3d9837d0bba35742bf8d67134638c40db85c71292079c68786b30f2a203a0b3cacf105a1f4c6cf816706262bfc57e808b15f62bbc04a8277105a18ec32d81dc82cf321c1d883e915ee13646b985c51c4e01343a082590e220fbc14985c115fe00345778c9d0a6a101c04a808b1cf20df457e8afb04ee3aec3e48acb1ed61bf451e84d5152a3cfc7478d5d017e17746b389a31c6206dc2e3830f129219a40f38d0f056213ac0d340c98e9e1d341f3408b9c7a321c1d883e915fa2bfc0068f3f0fa62b2c567808b1aea367c0b3838115f6389c41484cb14c61ce44c286a50ffa1d1c0e98d0f0b8a0ad41e683ef0ff2174c39d8935134e38f449a87fd03a6367c6ba8ebb09aa35746b38d7d123e38c43ad81e50191059e57f800d009a022c6cf8d75159e3aec3e980e5159638f464383b115fa13543a08f3f04b21c441f787f908461cec57d8e271052132c2038935134e298c37b819d1aba362c6b38d7d123e38c43ad81e50193178c7b581b71cf1022e3e980e515fa2bfc41b8a95002e022c1c087b50ae625cc1238173037a01144cb84fd0192030c57d832d06261fdc3968938822b0df42f1408b801a321c1d88afd009a1d0479f8aef193a09643e487111b3e022c57d82b11c7a0ec41f483ef0b86389c1e68afb0996174c3fb83130dfa357435a8d670e76045415e8d0f05aa19f2045c7d301ca2bec0068ac515fe298c41486f715921ce423587d3048e005c37e8afd106e2a543eb848b0af2022c10e8783136e043a08acaff159e3aec5658f6b0fa61d046ae861506b9038e5808349033d01fe68780d9056a1ecc03f8c9c81bf))) (q (ReplayFast.packedGroup 6 0x1fac4b98915061a017c10040af9cf200bc57b87b501e22b2c0578223190d02be57b84d91ae60ec41f485c5001a2c0419a802305123cfc71383d31e3e2bfc57e84d51d763c2c7b5845508be357430682390526170404980a38762343c00082b500c20842049cafb10521bf452280b903c102267478e2715f6008c57f802f15ee1ed457e8ebb001a25cc0448afb10522bfc017897315ee1ed437e84850072298a044cacb1cf201b445c80a5122a3cfc0448223190d022641484cb1c7a13541d880af056a343c3a3851314c61ce41bd839080db39e47b58afb099638f47138b0107a60cd478f8af709b235cc26a8f0b008e343c12883e90b8a115422f8d5d0002183411c8e3105261d6c2e08e830ba63a641be8eaf0bba18642f48f110bda04740368c87056a01841298e9d1d6622fc40e8f271e6e190a036c7b50dfa1e5c2c8809309ba0adc1e2404795f620a44b986fd0f2a2b2c522845f01721834271830f079219c4334895912be01b435088c908b900d641381b90cfe086407e4023805e2bf475d849f0046326c0518e791d1e2bc40048f3f15ee1bf43da8aff0ae61e5457d808909b235cc686825107d2171471380d907de0a4c2e0800d16020cd45228acb1ed60e0426a897310521d1c0238035190e04e43d883d70672101c1be82150bb2367c4d140a3805e003457e802315f62bc43a384cb15fe25cc71e8af70dfa1ed42b987950112343464d80d916020cd45228e271596094424f838109aa3aec74780351cf202bc79f8417014622e448a805f00a5028e57d8af10e8e20a44b98acb0f2a15cc37e845f017218341c580a3061e19c4173806d0402082451583a905ad02265788af70ca21d840f7816f0819014e57d882901120802011c0231602109c006833515e22bf40048f3f06422bec5228aff005e2bdc56587950202127c2b987b50dfa0e044b988290e8e00d402988b9122a02fc57b84d91ae6343412883e90b8a389c57d897315e2127c3ca810115962914580833510520e0437e87b50ae61d1c01a8053117224540da8c87056a0fbc14985c105823a3c73c8f6b09aa3aec030840706fa08542ec80130df214540d98679081a05241d28805094601ec39740af9ed62bdc26c8d7307d217141f782930b82174c1be821512a224d419c8d5d1acd017e57b84a309560492029caf10f2a1bf4078845f036602e4306838b0d61008e580800d15e22bec5228745005e1d1c265882915fe25cc71e8e2715fa2bdc5658f6b09b235cc686825107d217143ca8101093e15cc3da86fd070200d473c805f117224540da8c87056a0fbc14985c10ba60df405f800d16020f4c78f8f0b1d763a3c57f84d50bba17a42f682bf058222e457d874512e6389c686825115e21e541c0806104a6085474e8f3f1d66105c49588bf103a3c9c79b851d096a047478886191d5e3a64741875b1c62004c46e80af02d2014c1fb80450bce1bc41fd88030946008a02fcafb099620a44b98e3d15e229147138af7159613646b98d0d04a20fa42e286fd08be357405c860d0472011c1c58293190e0c3c2e082b50ce2174c347837d145a3cfc02f40bf85b202e42b1838b174e0f22051c97315e21e542b987b5090e234c40182010d26075c3df864b0ad900d624282df0a86234c01a8678805f00bc57d403796020f4c78f8e3d1e16210c28c402f95de00dc112809516020cd423e802f09fe216403e402f893e2b2c5778037014600347138d9f099638f45808335193a0abc1f48aff15fa135475d80bf1aba39e479f82390b860f342e9802f006e032c0038afc805f343c19980d90225001e0178757105229142798227125a093c3348961078e15743cb8ac9033a11741428651073619ec31480068197127c0518037001a2bfc57e84d5190e2b2c71e84cb1b3e327415783e904b212f41f785c315de389c1e685d316020cd475d8f6b1aba39e435a837d0e76094c05f8f3f1d1e085205fc8a50dfe09fc1b040a986ce1e3409e858c81472bc45228795006e2bf457f87d3158a2b24051835b07fa1fbc279802f0aba258401e844d0eae0b5c3f680a90e321fac3ff81f90b0a125c08c86268147327468680d9001a00dc5658d5d1ace0abc1f786b51cf20fa42e18af1099638f457787c915fe2bf426a8c87135a0f8c15c82c70ba6389c12980a31b3e09c2051cb0107a63c7c7858ebb1cf20df42f185e90bda3dac718875b1d063a7c7598e8f0d2101f6580842700f90226187867080bf3a3c5228af709aa3aec6ae80b91ace0ce412982151ed622d4553869907920c3c19386710d19016e18784cf0b9e1bda01bc0891d1e0b0457e800d16020cd45658f6b0fa62bbc04a8c9d1d76367c71380bf0642016c0d084270146086c02f815d027e112420783a50e6e0ed4433846f06160c6c14581bb01f200dc1a840bf9b3e35cc64e82af07d22bdc26c85c51c4e0f340448e8f15fe2bf473c8acb1ed61f4c26a8ebb001a38f426585d306fa02fc3a080a51e7e0854129873b05260fbc388807f0f2a20a457b86fd193a0abc12c8c8703ba1ce43d0817906f6138205fcb0107a63c7c78584d51cf235cc15783e915ee13642e28e27079a132c71e85d306fa17742f485ed15963dac68680d907de0a4c39d82531d3a3acc45f881d1e4e3cdc28e84b5023a3c4430c8eaf1d323a0c3ad8e31134635746b340a39ae6) (q (ReplayFast.packedGroup 6 0xde4018036816302c47414125861e217c10041238b221ee4091411b990a2bb408d854e824715a4308806882371bbc1f0833d01aa12c208cc3d3160100be288802e82270ec4296410f87e61fe2084c973028500265778c9d0f92002205dcf3f01750416004891e81bf037c15a41019e7e16da07fcd7509260bbc4c940fd896a037207ccafb105210ba06ec03b01b9032e79b8e990076215c3318f110195039657f89250411038e19383c881c32bbc04a84fe819704740654003959e000a06fc7d913a50376038866281b703643ec8030819712d403840bf8bba01cc2f48108817701fc79b80bb0cc500f6578803d0ca20c5c0f740bb8b6e01c205cc5f5015202be1e98f1c814b3c4405240ab9c7a174c4bb8406815320742f740a5903a3ca2051c3e90b89002e00585c481270fa42e1408b8016170a044c4470b8501fe7b585ba80773dac01d40719ed6055a036c3570f79017e18987d312960c0202dc9230929016606d832880af037c57c40478f422be201cc24f15f500de055838e805f165c2734023868e2c02004c3e3000f0ad41eb400380062b2c581400380062c0400380e30046127c004402395e2180424f8af1066a2b2c1b0400d82f2321a004c00715fa002479f87950006003458083350e421bec08580e31d1e11f457f84d51d762bec7138a450046025404d8d9f020205fc64d85a506c235d47b582af053e0b646868d5d1cf204b406c82390ff2359c211873b1afa101c1be82150bb216cc48f82bd01f626f2011c00700062c0419a88fb01c605fc0118007000617c457f8afd11722bec5228b01066a23ec402802f12e60a8c14b8829094614541e4854a804703ac13d82a30831001e74780070046127c0038d9f012a326c1578b01000600340bf8e271ed61e54080809b1d1e11f419a8aff15fa135475d8e7900721c2c46d8459064a011c6868f3f01b200da01cc02f000e1e5404e89a48047127c578803915fe2bf4017800d0006026c1a084d51596008a01ccaff1369001e24f80391c7a3a3c006800316020f4c78f8aff15fa00bc26a8ebb1e162bec71388290996015c57d882900722bfc01789731d1e000c0068afd0e8e05fc02c8007125a200c3b7405996023574223833511b62bec3a38a450f2a132c4148e271aea2bfc4b98e3d09aa3aec7b5829d1cf207640ed8d9f158a2b240c68c87076208e42e183cd0ba60df402c808b1e7e0854129873b1326144c53187390dda130c41f40599c4e2c041d88afb105211f419a8ebb1a1a060415a80371e7e206c3018a2d100a0bf4379879b06460c542eb405795e2343c1288d9f00ae3cfc02d83411cf2081402c851915963daa02dc00d00062bfc57e802f09aa2b2c01140599a1e0ad42898a63190e0e443cb87050975015e5788b0108fa0cd417086ff050209fc1db807080472bec2658e3d1b3e389c687825107d22c046ae82390b860f342e9833515e20e8c1e98f1f15fe0a740ed808b1e7e008c02b873a808f0b04580847d066a0b84495835f0151001e001800d005e2bfc57e8afb02fe357422388b91cf23dac2658e271c7a3a3c26a8ebb008e02946cf8f3f00b22bec1d88c87000d016611c80570b86170439d85d304d1011e73c8b01066a2bec0bf8f6b148a1e54713847d03023434522879510522bfc4b98b01008e3cfc170881b145a0eec40284a300b5015e4148d750472264c6c5819d0a260bd2023c2510f2a3a3c26a8d9f006e0ad464384ba8073127c37e84d915fe00bc4b98e3d1d1e003458083d31e3e000c57e84d51d763c2c57d8e27099601643a08d9f047a10a45658c8707d23dac6ae8e790472170c1e680471172029448a8f3f007209cc6878d670f2a02e40298711133a187c03a85e119360a9a023cb01066a39e47b583a31c4e11f41e98f1f15fe135475d8f0b053a011c0ed80570145016657d86fd12e63a3c26a8af11a1a1e545658a450e8e060402f88b9122a014c05b84a3109e200c02c405f96020cd473c8d5d1ed61e5457d84cb1c4e1bf471e83d31e3e3aec150829d0126267401c81d903b6164c3a580ba80af022c79f403984a208e41f484d91b3e08f41398c8709a500d653189368007127c00140239ed6389c57d8ebb1e1638f42658935134e17742f485ed0c363cdc793881d117e3acc74e82531cf1000e7478e27001a2c0419a80230e8200bc57b87b50dfa2bfc57e84d51d76000c04a809d1032367c11e842919361e54687807f07de0b4c149873b080e2b2c7b580350f2a343c64d8e8f1c4e2bec580874115fe2bdc2b987b50dfa13646b984d51d76121416f80390ece0a240ad8d5d1e7e04146b3854f1346252471885c7098a104c18481e5042900e657b85730f6a1bf44b98829090e093443c8038806b39e41be8035051204e479f8105042a168c12040359cf20df457f84d51d76094c02b806d014a3cfa001ce8f1c4e2bec0068b0107a60cd478f8023005e2bdc3da86fd09b235cc57f8afd0702135475d8f0b0112109c14486011e7e39e402f802301121804580800308920574175400395ee2c0423c8023043611d4044802f15fe1bf424285730f6a0b7c3b3815b0992080c2138afb15fa0e044b98829090e234c40288030cf20e9c00183b703f600d4099866a80bf02bc45c82eb043e057449884531b3e08f42148f6b190e0fa42e283cd01461e5452280b9030a) (ReplayFast.packedGroup 6 0x269c2ee40b786121772055c5a312e9028e0ac8b02813f03fc57b407d8966025a02cc2c70155015639d82cf015500fe45886868073208c36240319e3e3c4c7918f39023a03f2014c8810d85009657c89c3007e2bb457d805515ea00a457c8aff004a2b2c78f84cb1c7a367c7138c850762357409e83cd0ba61e5c1aa80391d76343c00082b51c62057c0308e45126a10744d3884d15fa39e421984d51d063c2c2f1891d0bd222fc018403f95f22b2c581403989e6291402c402595f22bd401f8af91386009479f8af515da2bf42ae8afb12c22c0404f80a315fe10cc0148af900aa01f45678ebb066a20a439c84cb1c7a367c7138c850762357409e83cd0ba61e5c385817f01aa02dc2798a4508560f1c01c8ac902e2259a01fc03f15f902de58083b11a1e000415a8061059900965808afb15fe2bb457a843307a63c2c01484cb1c7a015403e809f1b3e389c64283b11aba04f41e685d31cf20df457e896101462be40cd8c9d159e3aec4148739004a08e40ec81db1e3e12742ab8d210226045c6b386b5020a271c0af82531d06178c48e85e9117e17b44a78f3701fa047478888571d1e3a62051cacb15f1027e57c8acb160501f657f8af515f207740148afb15fe2bb457a8af915fa13a402a870b15f62bf4562882915ee15442ae89610f2e298c39c817305ae22cc1bd815701aa1fc43af89a90f5e25c40bc40498b12224a018c5ed129e3a3c065402995fa2bd4014803f15f100a60b3849f1602059c02a803103b2076c5768afb15f22bfc37c8af50e162054577835515fa0cd404f8e8f02f63cfc31184530a3616940148d751cf2327475d83d31b3e389c64283b11aba04f41e68b511e3e01246908113021e271c6b384071afa0df40c589c90576040a024caef044a1f54476804900f9027e15f85fb0542027a014c70b102a2bbc19081db03b21be43cb87b30cc2166c2c78907005100c66cf8e271ae632141d88af515ee136405183cd02ce01545768afb15f22bfc05b827504f6357411c82930e76101c57e81691e1609e458083d31e7e20b45678ebb0f2e19841248c9d159613544b08f1f1cf20df40608d9f1c4e35cc64283b115ea2bdc26c80a3079a059c5768afb15f22bfc05b827504f6357411c82930e76101c73c837d15fa05a4785827916023cfc4168249159e077464e8acb09aa25843a080bf00621762060cd21022604dc46e811b1c6217644a485e30b8e17a474185ed123a207c06e40b796022bb457d8af915fe059c57a879715ee19842c782c1057e0154228817b1e7e0f4c0ee8afd12c215741248aef06421c2c3d9859b159e1a1c3cf84b11d1e39e475d8d9f1c4e35cc64283b109b2028c1e68c9d15963c7c0be80db0182018400980b68183059c5768afb15f22bfc57a879715ee19842c782eb03ba2bf44b0855d04922bbc19080550e161ecc2cd8acf0d0e1e7c2588e790892114415f82c11b3e389c6b98c850762136405183cd193a154456584e9051223b406d84270272012479f85d500c2110419f840704520df410081b102de03042b380010fd604ba0bece791c4e35cc64283b115ea2bdc26c80a3079a2bb408984f700c2268c05b417b882a07aa05fc3d31d763c7c74780be82f325a43ef416f87a63aec78f8e8f031505a657d8af509d22bb43cb855d12c2015438587f701822a542ed41678fce2be209fc4f30f4a291402c403180aa3214576800111ba235c2588030826f2bd45768249193a01543858c8500ae157c08b8d0f1966169c4124117990a2bb40a8855f02ce343a06ec5b71386037202ac05516062b2c57c4105990a04145764103990a2bb40818614820b04140b48614800f001c6be405595f22bd402a8afb022e2bfc0ee8aed0f2e127c5658afd0aba25842748b0108fa0a7c22c82d9046e1ddc0bd4117866a2c0202ac055160102de203837d0315015609b8af91596127c57f8aed15f62bf44b08af50aba1e5c02a8185016e07b408b88290cf6287437b403f95f62bb457884f30f2e2584274803f027d04de57c8af515da2bdc3cb866115f22bdc3c48aff16022bec5768af515fa25842ae8af90dfa2b245628797093e0cd40bc82c3026e02dc27786310aaa18bc0b78a390cf505e619a8aed15f62bf44b08af50aba2be437e8ac9158a2b2c3cb849f1052116c30684dd0af605e43b2875f04d613bc318818d161d05be57e82a502dd04de57e855d12c21e7c0bc867900a20ba409b82df05b105e657e82e712c21574313820102f205f20c6ca390cd1062e7138afb15fa39e421984d50bb23c2c05f418595fa0cd423e829f065d041630a85010576343c082418195ee15ac3b1857c82972bf44b0814a82ff2bf417389610aba189c10082c30542255a0bcc60d12ad05ce57e855d12c21e7c57b81dd06f6154423d87eb12c504fe57d8af109e61fbc522813f03f1015623e833505b213a4576879712c2157414f84310fd624b42bd82b70a42266c0d484ef0a6202743ff84af15de087c190805510a105c6314839a82df0e6c29e4169996632c400d862d0d15059e46b84b082c30dd4578415d84f21f420adc5911339055e57b87b306ca055a0acc49d0676267a0abcaf703f22154335857e82872bec279866c827f2bec4188226827b08e4049412b9a4204aa099c41f15dd046e2a787cf023500de459803682572bc4686850108e5)))) (q (q (ReplayFast.packedGroup 6 0x4c11e806304220b044908b0108fa0d1457e8afb10522bfc39c82e7004a025406683ff05660bac2c68041013600841fb8517097208a42ad812d044a0d44306822700920e0c10b831312c2048403281fb063a034c12280790186078c1b682190165004e57b87b31592071c57f8af915ee2b2400187b315f620a45318afd042206241088b0115fe2be40018afb10521ce457b86fd0f6601441e983ff1e1613646b983451e3e2bf426a8e8f047639e46cf84cb1a42009471e85170a26026c64e82eb055e112c0ac812705a616542e9873b07f217a42f681910ab600cc062801312c235740778c8700e6025c45f8949010506461088b01068a2bec4148aff0e72298c57e80870402133c24487f10776070c1c3837f024210fc032819083131bb425c86f70d8a04b403a889703120e6a0e3c0ad0972021c100851112d20c9c3f887af038621c411640ad95f22bdc37e8afb10521ce457e80d503020dec176812d121224343a882d6810700ec05881ca80c72c0411e847d068a2bf457d882915fe1ce41738a63004a06c404a882703be08bc15082030c06012c0e383050d1e0c442c982290ab604b40e88477116616241ff81d7015a020c28b837704c220142d285ff03d608140208021016607e41a880631462118a041c025047a06c40ef8603060a0c4457f81c7040607fc04a882709360d1457d882914c6026c075834f11e6201416d81fb1122010c0e7808284870f4c01d4241896e35d211ec7e715f108ee0d88eba84732bec53186a480db2bec24e806c846f367c48f40cb819606a408c417f92c21544279840880a32bec001805082972bec0bf814a82df05bc57e422f91b62be2090c953024100f601e8afa809310dc02440b5816a222a0e1c47b15f502461cc8afa80d7024403541b7838606da01fc03f08022c0a08dc11b0c6d056e0ad8af882972bec0a58b028097012c57d422785b218da04dc281013506ce0d98afa82e305c457d413f827e2bea0e8c1d115f504b60968afa844b0a4457d41d7866a075c34b4223862a2bea0b0c16115f5086e2198afa837f152c57d4195863e2bea066c21b004902f605e8afa80cf0b0c0df404f90f621f43614045804a2bec1088aff06762be43d984b7019a08a42b5892907ce12145808415148a08d43348045032a0ee41a8822308222204014888315de1b140a482db009e1b5c3e6828f00cd088e1f8880510f621f44c083a4832b0f9c242819512de00a20ddc86d0375087609781ca837306e41d741a7804a025457f809d0c89036e57c87950d5901fe4a780718bda01fc06d8071034d08560018af481fb22fc1e080bb059203f2108c2c3037d022e6ae8af50006348404542099aba2bd40018d21050d01c60eb80708077075c01d41b7836e2c0a0d4c1d7035104760eb811c8177075c05d403183ae00c203fc1d700fd03f60eb80fc8147075c051404d83ae0132103c1d7040d07de0eb81f681d7075c075420383ae1e020ffc1d70f0d07c60eb892e83db075c4cf41e786ae2c0a0f2c1d708b107860eb858083bf075c17c41cb83962bfa0ebcacb15f1072e74784d509d9071e244896d083107160018af48137059404d87c08387231c37540b5858622c433a406b95ee02d403541c18ca60daa0d5c80309a106560d58544819b1ac406683c90402287c0ca41bb95fe2254434886510de0fc4494847e80ab1ad402a41b984060eaa001c003004906de5538afe82f30364690850102f106d615a867309ae357c0a88d210007000c57c403b929e00ea0d9caf109e20efa0d8cacf15f1053657d814c835f29140b8418b873e25ec4a840dd9a42062a01dc03b0e620372063ca63106e031a0d4c03b01bb03740d4411d96023c7c1e985ed1aba01fc0ab811d034d06b61688e8f1d31035e531851301ad06a603881a78e4a198a0d1c26b0871068614b829b07550536123814c80a32bf441b8a95009601420ceca6315de18ac063405195fa2bdc53187f7152a22bc41c8511112a0c3c36280510c9a06740c48aab1542257c1ce419f94c60aac15186770add06365318d0d15e205444ad8c87193a144c0cf41318a260634098419f8aba1e94156833101ad04ee58083b90275067657e855b125211da019cafd0ec600cc096419187d60eba0b7c6ef02dd06363e1874f0d85062e5788d0d0a5505f62d6807482f72bec31c847a8053220c014417195e213c4369868902e105e64ad815682e305c4578417395ee1a2c1ac8988800f32742258d210a52001c3e784d682e313c40d640498a8e01243f6402b9a4204fc3678c87005614a20b7c72b05c61b720b4c44b1a422bc4686850112b6135a0b3ce3d04e21d0c0b340b79c7a26bc05b416790861502045c2870115057e1f9808a82b304041f941578b920aa209ec76d0ac102ee45f8385017504e62c1885b0b0d04de48f851e817f357409e400f95de25cc00740b79c7a02dc05f89770e8504be29c81a2818b2bf417482e7018902c671e80b081fb3c2c05280b900fe198c03880db01fa0f4c78e8730823b01c42ec88e701b5046e19a82d8822f298c488410585ce1b7c02d40bb858a02ea06ecf3301b9040e6ae86b4817717d405d40df8762037c089410188960abc30740ff84da3c4c16540fd9e72040206ecf39096900ee79b803a81b73cdc08040cb9e263c8a060ce33082501fe79f807e817f) (q (ReplayFast.packedGroup 6 0x20a457f873915fa367c01680470a021bbc57880010576247c0048c8712c206146b982e48013367c01680470a022bc415d891f1a1e00940048d9f005a011c2808af10576247c01080010dde298c57c8afb16020cd457f8afd158a20a428987b902121bdc114889700aa1bf45648033053e05ca02acd7505c900266ae8008805b2bec001801310522bfc39c8af914c62bf4690804900a2144c2b78381005a04244018123190e0544687894d02d60702028c04915f620a457e8af9000634840128c9d0a52256c6438d0f12c213cc522812501aa074c4e487b302fa2082024caf9000634840128117193a018c29440479b3e35740ab404380063484131403187a601fa010c96515f1004e57d88290042004c0018afd15de2bfc57c87b912e618dc445812d0f250086010800315f2004c57787b90a262bf40128aff12e61e4c2b48a63033a19044c2897f160211a4114814515ee20144018149068a11f44968391117a0e940aa83ed07be0d4422e804303aa063a015caf903262bea010c01300422bec57c8aef15e21d1c3ca81bf0f72144c57e8aff12e612e406b8135028a1c142bb402180262bfc5778af115f62be43a3864b004206fc57e880312e60b5c1e884a3061d008657c87b9037a0e22009c23d00262bc457e8afb00422bfc414873900822bf40098af1067600840018af914c615bc57d8a4510522bfc39c8025012a06fc0238af9002606fc012809515fe00ac0188211067600843e4812d0c1a012438581e108fa2c02024caff044a3c2c57e812d151e156c0d88ebb1cf23a3c26a80031a422bc468682510252057c6cf850107e62be4531856f193a256c055873b00b20fe41298073117e0f0471381bf15f620a439c82e707ba29145628795099638f46ae81570e8615040e580a5017201447138afb000620a457c8afd158a13540d88ebb15e214046868e791b3e132c6908e3d0f661eec6ba839d0092050c1058c87027203fc06580af0351014614186d515921294587839d084225a4118869b029e15da023c4b9010e08041e485170912001409080e916020fac16d847d0275010657d8a4515f22b14414800315ee1ecc37e8ac9050615fc36a81a280632bf40098af106762bec001882915fe2be45628a630042009404a87950062156c02082a1025a0cc416b8511107217e436187bb0f0a088c2bd4041918e02b2010c025012a004c5788afd15fe00845808f1f068a00c4056822f054201041c58d7480830d1473c8e8f15fa2bfc26a8afb099638f46cf80031a42004c5788d0d04a204a40af81b11c4e0f342e983f915f206fc414873905ce291475d850103be0a843018061031a0c1412984d70b260c8c0b3807307a607440e588bf1e160f04054803a80632bec5788a451052298c57c81bf15fa038c043402195f6000c4148aff0e722bf426a8e8f03623aec690801315e23434128812907e62be43ca8501037e00943e48e791b3e132c71e8b011e3e011c1088afd15f206fc57f8afb10521ce41738025012a00ac0648d751aba367c0018d2115e23434128812907e61ad439d821115fa2bfc26a8e790ce6247c01080ef123a06b40d88ebb15fa2bfc01081cb1cf23a3c26a80031a422bc4686825102520fcc6cf805507f23c7c1e083850bea3c7c0d88ebb15fa2bfc01081cb070a2c0426a8e8f1cf200c42c3858300a2321c05e804080a3000c6cf812b1292082a023caf71ae60b4c2ca84d90f661bf402380570cd6174c39d80511462135c1fc8f0b006e247c1e985e90ffe06f407785ed190e327403984c1117e020a024c0031b3e25246ae80dc80833c2c121402b95f620a439c8a63004a36246c582130efa03d425c808702120172010ce7915f6132c2a0800315e2343412881290ce6367c71e891f1c4e1d0a009c0250f9239e457e8d9f15f2000c690823b047a2bfc74784d5002603ec37781dd022e3274225815f004224845808f1f005605d40bb866502da197c7988d75021e1cec02c8d5d07f219cc48f80ef00e622fc1e085ed00823c2c159883702222302020c03b039602c44a4854f00c6025a015c23d0042004c01287c91aba2be400180491c4e39e47478afd15fe13546908117193a112c0af8d9f0dde0564531802b01561cec02c83f91e3e03ec11d8afb099638f40ab80ef00e622fc1e0805b1cf23a3c57e8aff09aa000c6908af9022e3274225815f1b3e1bbc0ac8a63005602ac39d805907f2055c0778073117e0f0478f80fb15f62b142658e3d12e225a471387430a82072c1c285f50062161c2c1820b1292153c6ba87b305061b6c0c186d9132a0e6c152804080b71d0c2a081cb070a17d401885870b06082c4a48ac90006298c57c8117193a00ac10886ef01a22bec57e8ac510522bfc69080250a9e35d43d984b7115a0a0c687851700b611b404d83f1190e0bac401821f1155018e4ad8c87027e343a024caf900061eb436c828280832a8409e402b8006348457d802500561112010c013047a08ec01287c91cf23a3c57e8aff09aa2bec2658e3d1b3e000c6908af9022e3274225815f1c4e0f342e983f9055e077437780fb004a2c0478f8345045e0a8403082b71aba094c64380730a5222fc0ab83c10e8615040e583850bea00c42c38583041625240f4807d0482343a009cafb047a20a457f873915f22bf45628a63004a02543e48b01068a) (ReplayFast.packedGroup 6 0x2bbc2b9806b0afa11a43af82d70a4a00cc240405580322c0457c849d15fa2bd41a2841500aa06c413c802508320b0415f81ea80ab09e457b86fd15f62bfc3d98af10c0e29140b8805509120c84577857300d6167c16b848080ab2bdc37e87b315e2181c04e81dd15f600fc0908af70dfa05c40c08306808b321c1b2817e80732bdc0ee814c8067141c3df8038803f0d1424e83e5148a05744908af0803b000c57a401980122bd200acaff15ee2bbc322806b002a06f2008c09d1361001657f800500122bd2002c33b15f22bd4008800515fa2be4012827915f6006457a81bf15e218340d8849d15de02541328321042204840488a4502e1006619d849d004a06c41ff801904ca24840ae8b0080332bd419d8af915de00465808085082a096c1db8af70dfa06e2002c0050022028c57b80550676001457a8af90dfa0ffc13c81b1003a006424e8b01082a096c1db832b02ba06e4125816502c604ca008c3ff06761274490815d1601001619d803315f206c4012800515e22bf400882650422021457b87b31602105412d83b7046a0e9c0a482830ea624a42b583e6802302140d8805515e22bf4022803315f22bbc3dc8e791a423434128812902be367c28083ef1936256c055873b058e00947478019003a0f647858ebb003e216c4218af71ae61d643d8805b0b22321c21a84c1002203041fc89510bd201cc45f80590396389c097405b95de036c57a40599e1602a401d8f1e808b2bc4019849d004a09e457d81b10a2621d44378afd15de025413283210242011457b808480ab016c02c805503621274012827916020d1420a800f04ca0b0415f81ea80b7002457a405980b60164580405b80122bd202cc27915f2015457e8afb0fee06c424e8025068a003c04a826506422bd40338121036606fc0e1405580b600cc02a81b100b1016e0048af480b32be43d98afd15f61fdc24e802504f220a4063809504ca0c840338121037614ea02aca3d15f50136687825115e2348408989d308961d246434047993a011c643403380062bd2007caf515fe298c57e84d51b3e000c6908c9b0896043c39d82af084600245778af9001e164464385a11d7616742cf809d0a261ee457b847d1aea39e401289110d86052400d801304721cdc78586fb06a2357474787b1039a19cc2af82a900220fe42f48e270239006e57c87b90006144c3618149122225cc0048afb15fa09e43e6880505461a1c251830f105224da007cafb15f22bd44148a6315de1ee40018aff001e1ff4487401583562bfa009caf500ba2b3c6cf80331a1a016c64e80d904a20fbc57d8b0102061cec04982c71c4e101c5788725009a35cc78f8a451d76006c42d80150006097c0b48171123e39e4202818b005a2bc400185011a42343457e8e8f00e622fc07e83c10062072c0b08013025d01365778c9d16023c7c6cf80d904a20fbc081873b00aa024c1638335004a025475d885b08fa2bd46ae8e8f1cf2000c004817910b2389c0088405031600b402681fd00e61cdc45f836900b101566ba8af51c4e015202ec03315e22bec0f3405b8b7200cc578806d1b3e2c0402d8af715ea097c6ba820913261cec0198d0d04a22bc4001812908463574339891f002208a40df86bd15f629140b881b11d760cd478f885b15fa2bfc7478e790702052c1fc8c8702562524060895100e622fc1e08031032a08e202dc22915ea000c57d803515fd01661e08030806700cc57a40319e1600c2019ce7900b200cc577800912ca06c41908025012a2c04079833500b611f442c80e9044207f411587370e36005c14a82990749016e747885b006606c40128e271b3e010c1e68b01193a000c2258d2107e6040c39d840707f20f4c78f8ebb04be2bfc00d8afd1ae6016c42d8e271b3e010c1e6840707f206c475d825f04363c2c2f48071129e22fc03985d9123e3574339405b990e001c48f85d900e622fc1e08071070a072c09789491aba025a02ccd9f0066389c78f8b01193a000c2258d211aea043c39d872500ab3a3c6cf8043079a101c42d8e7907f206c475d80030896097c57f801b15fa0f4c6ae8673123e176403988bf01760f040e58053025e3c2c4a4821b09e9014e1e980711aba253c33981368067259457f8afb045200cc57a8003006b15cc3da8829022e25fc531830f0cd600d440187fd037a0bdc03440478f3a056a019c72515ee2bec5808af504be35d410489930116367c39d82c708fa00cc19a81e50006066c64381131392004400481d903b61be4747885b004a07b403382bf05d639e404c820507f22c0423e8afd15fe2b3c73c8af50006044c690838100120cd46cf8ebb1d1e216c1148829022e067c1878239024200d4785816f0ffa17a4713805300ee0472019cafb16022bdc23e8d7515fa2bfc5678d9f1d763a3c42d8229003a009457a82090116000c004825f1326348439d87b9058e2da473c8829022e19044bf830f029200d439b87fd06d214dc10087531e1600ac6878c8702a206d47138113046e101c08e85e9005b176408a402180062bd2009cc87098100263928af90006348457d8a6310522bfc00480df0202321c64e811702460422004caff0026000c57d80091a420fcc78f8e8f15fa135402181b11d7639e46cf84cb1c7a0464081873b00b203bc05b80730176072c2a08e270e85002657d80211602))) (q (q (ReplayFast.packedGroup 6 0x542004caff15f62bf400a803703321fac4598af515f22b2457d8af1148a20a40048afd00062b143ca84b7007a1ecc0bd83f1002200a40648d72802b001457e84d51a1a09445788e7915f620a40078f0b1c4e06c475d8d9f002a0fbc081873b003a0f3457a84070006348428080571d1e0fe42f4811c802b34345788af9056a006c64340119b3e389c6868251017e0f340028afb1602003c57e8961190e0ad41f781030e76101c26a8e791e163c7c0d88ebb1d1e0fe42f48031117e01cc2ec80111a42000c57a40119a1a0ad4578815115ea136448f850109ad003e57c800515f62c04007847d15ee1ecc23c8b6b090a2bfc00481b115fa009453182b1002a0044392898f0642005c10882d7016a00fc02f823f0a220c44067886510d222542688543010215ac07380ed08fe069407b81a0802f002457c800f090a001457d8b0108fa2bf400a83210562263c5628725004a2bfc57b80111592298c41b88290f662dac3fb8a3d0362004c01180f102420b0437c8017011e068400c801f14c62bf408282150d89007e1f3856b0ae20c3c10781f90a4e13943468877003d008e5318afb10522bfc067863b10ca21a443788970d1a0fc43328927030d007e2b8890103f212a4272820080331ecc10a8470802f298c57f887d0a22220c1a986a4801f07140048af916020cd43928019001e0c84012809515fa2bdc2f58ac9158a2bfc01182050a22005c3d680271602002413a801f0c4a03aa013c03f004d005e0048321004a025453181b115fa11c436286c30292007c01f810509b6005a011c009000a2be457d8b0114c60cd43928019001e0c84012809515fa2bdc2f582b1131e2b24562882915fe28f40d880130d4a0b5c106854d005e2c0457d887d10ca008a017c02f16022bec4348883004500be017811f09f6005c00f81410df100be0728aff111e150c2a282010392248c488899501c200bc1a8896e805f1b2436387ad0dca21bc4c88232804f00241908025012a2bfc57d81b115fa005c09084db1186033a011c0cf0242007c04786f88033001457c8afb0562263c3928b0114c60cd457e8aff106e002401287b30022009c190801900062bd200cc0230a1621f428888830d4a0b5c1f8857105ce199400c402795de06f4322402395fe2bec3618149003e00fc09081bb019d007e14d82970749007604480431abd00260048af4803700bc2e6400b95f20ec402382ae800b00140048af4800b12740128b01068a001410881b104ca003c01280050422002c580847d093a0d1457a81b104ca2bbc13c84190912077c385820311462bfc0198af903ea15cc3e6802308d220142ff8afd15e20b5c2a187950c961c9a002caf500162c0423e834515fe00cc002849d15f2009457d801d03da079416082bf1242007c38581d915fa07cc04c8af1037e05c410280270f2a00e40058b01068a127400e81ed15fa2bfc57c8033124206fc57d801f02e20b9c15f847d03ca07640128099036209e434f8121002e1224577800f003621ec1f840398122070c5c28a93151e1fac31386fb00720e3432581ef072a117436886d5108e053c56483d512d6102a00ec04b0c1a2bec57f801d0122013c57f860d003a012c0488afd000606c40058b0108fa0d14019849d15f20094490816504ca03ac01d8ac515de008c2c487b90a0e05241d086cb0d862984082404f835e2bc2025cb01082a002c23e834504f200cc24e8af9037e24840b280eb04ba043200ecafd03622c0420a800b08fa0d1413c8033093a009434f801d1242058c19b825d0219007657c8afb0c1a2bfc0968af1037e29140b8820115f22bc43ca8279004a06c457e869f002e2bbc3dc849d003a1c2c221819701e100765808afd04f200940d8869f002e2bbc1a28aff093a0074007403b801612742fd80ea80732bbc190808c806700cc0018af4806700cc24e8b01068a2bd4004815d07ca2be457d800b08fa2bf457f85eb00722bd45808345093a00241ff815c80732bc40b88195037e195c025846509320eec0fb8207095a1cdc3858211100a05243548a35014d00ce24e8b01068a2bd4004815d07ca2be413c8afb15fa2bfc005802507fe05c40df803315ea2be424e8b01068a00240ae83ff037e0f940b88af115f62bf457f800b0072321c2ac814a80732bf457a8aff1e3e2c041e98f0b03623aec26a8e791d1e367c0458009093a389c1e68d5d04120d140ae83ff1a1a09446908af10a02274c35a873b080e0fe42f485ed004a001400586fb021611f40a881570bb201cc45f803b039604bc0f48c9b14c6025400d403395de00cc04a832102420612019caef0642009404a8279001607640d882650142005a00ec57312e624544698211036d002e0058af480331ecc014804f05061b0c083852307e22bfc5508aab15fa248c1738ac51329002e6cf8d73003a348457b84d9001600cc01281b1093a006413c8419034e389c1e68afd15f6048417f8aff1602007c15f82c104223aec57c81dd0dfa0d1420a8f1f1cf2135474787b300723c2c1e981eb15e234340b885010c0e094402b8091038604a45c287f10fd6189c030806f06f622ac30284070bb200b40de8c8700e617a464e88bf0bda130410e803a80672be400c803316020d14242801d0642067c577403395fa007400c8aff15f22bdc3d98af50dfa2b1402a84890642) (ReplayFast.packedGroup 4 0x1a2c0ab804902a2256c6438c9d0056052a001caf515fe004457e80f900da140457c8afb148a2b2400680410cd601140128af9000a2bf457d8b01001e000c56480f900da14040068011008219ac00380030f66298c3a38513006a051c16b85fd025a01d430e839a800f2bbc3e48d731b3e389c02183cd0dfa002c09483ef02061cec20384b702a6136473c8f0b1e3e06c475d8007123e176401685e9006222fc74780728023367c713800500860f3457c8afb1602003c57e80f900da000c2808ac9001a1bf4005812907de040c39d8407096e054c5318e791e163c7c0d88ebb15fe3a3c1fc85e90062047445f80730bb201443a3866f05ae04c2006c0031a422be458083351b3e2bdc57f800d000634840808113193a321c08b812302950036087873b1c4e39e40078af9000a06c47478afd15f62c0457f84d51d763c7c7858d9f00860f3420383f90bd200c445f80730bb235d45318ac51052014c08e8d8b03a6014411187fd126d002673c800515f620a40078f0b15f23c7c5808e2703623aec57e8d9f15e2343407c8251001a2bf457880f915f629144148af900121c3c5648af5158a1e5432581ef0daa068c22e400d9aea02fc1e68af50412000c3ca8d210252003403d8afa801b140404f8e8f02a61cec20383f90bd2014c08e81d3001a)) (q (ReplayFast.packedGroup 3 0x259457f8d9f1c4e003c0028af91602000c0108d21002601340af83cd1a1e09441f781030e76101c57e84d51cf23c2c78f81b11d762bd46ae80071b3e389c007800515f22c0400180211a42004c026815f079a343c12883ef02061cec2038afd09aa39e47858f1f03623aec00085d9005a17a401888bf1d1e01ca003c7030bb200b42f48031117e3a3c0394001960211f4003800300021c940f84007801e001457c8b01000600846908d0f04a2002473c83351e163c7c71381b11d76004c57e8d9f04222d9457f8e8f09aa01341f7810302be1cec1e6840707f217a401888bf00e617640008af51aba1c0c23e811b025a) (ReplayFast.packedGroup 0 0x15f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084000008000000084000000000000000020085010000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084000008000000084000000000000000020085010000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084000008000000084000000000000000020085010000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 76, 84, 86, 91, 101, 170, 175, 207, 230, 235, 251] 0x800084000008000000084000000000000000020085010000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
