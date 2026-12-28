import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x144858)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xfa1842e84d) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0xd20c414827) (leaf 0x116a2b)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x10c16f) (leaf 0xc057923a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1f23dc74879)) (.fork (leaf 0x14227c4e899) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x16fed829e)) (leaf 0x1822fc5c841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x157ea854e)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c28821) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a62cc49883) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1e43b857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1161fb)) (.fork (leaf 0x15a29442825) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x1ca33462885)) (.fork (leaf 0xde1ac3182b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc58871)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x42004)) (.fork (leaf 0x16a2cc51893) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x15069928c)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfe1842f84f) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1a23346588d)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c629c528a3) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x20230450841)) (.fork (leaf 0xd219424829) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1f23646a899)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x164ec2298)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1aa2d44a885) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1aa34c49853)) (.fork (leaf 0xf21d434859) (leaf 0x123896))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f47687d)) (.fork (leaf 0x1762b45588b) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x2bd)) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21bc3582f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3105209411821441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x7f07e)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(start h 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x14be9028a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237468861)) (.fork (leaf 0x19a2b44688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b63346588b)) (.fork (leaf 0x1e21c437831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023e45c879)) (.fork (leaf 0x1c23045089d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21c434867) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22844c895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15eeb6294)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc216428821) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x158880)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1c43684d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14621441803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x60040)) (.fork (leaf 0x1722d4598a5) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 44 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 49 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x1546a128e)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x10915f) (leaf 0x1c228430821))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d2394718c5)) (.fork (leaf 0x340580a012223044010) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1e43a855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1816fb2a8)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1ec3783f) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1161b1) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x14e86c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xea1a432863) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae2644b887) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b232462849)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1c237c6b85f)) (.fork (leaf 0x18e25c47887) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x2a04c02803)) (.fork (leaf 0x17e2dc59897) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x14968b288)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1f43085d) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c237c688a1)) (.fork (leaf 0x1962ac4788b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc34851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23d474879)) (.fork (leaf 0x1422744c891) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x172ede2a0)) (leaf 0x2023045f8a1)) (.fork (leaf 0xde19c31847) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422644b889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee35c69897)) (.fork (leaf 0x102a03) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1da2b45288d) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x14a864)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742c821) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de39c718a7)) (.fork (leaf 0x16a2744a893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x122814))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e29c51887) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15787e)) (leaf 0x1131c5)) (.fork (leaf 0xe21b43584d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e234458871)) (.fork (leaf 0x1422744d895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5602c)) (.fork (leaf 0x10f1b3) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 55 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 62 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x152e9e28e)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x15e27c4780f) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x120810))) (.fork (.fork (leaf 0x105145) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17def42a6)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a424829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc7386f)) (.fork (leaf 0x17627c4e89b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23846c859)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023fc788c1)) (.fork (leaf 0x1e2304588ad) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x14d8ea)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c619431823) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13225c49817) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15a2ac4582b) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d2344648c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fe3846f8db)) (.fork (leaf 0x11e22443883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x14685c)) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1c236450861)) (.fork (leaf 0x15a27446885) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a32c4584b)) (.fork (leaf 0x1e21c436851) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844c821) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x152874)) (leaf 0x2023045c841)) (.fork (leaf 0xf21c434865) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c819) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622bc5388f) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x161ebc296)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x380400610b816028020) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xf21dc3a869) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e2b45582b) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x2b5)) (leaf 0x1ce32463847)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d45a875)) (.fork (leaf 0x1ba2844e895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x1c23746689d)) (.fork (leaf 0x14a23444885) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x6604c)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x156ea6290)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2e851) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c4b893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x121812))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2b452885) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x15587a)) (leaf 0x1ca32462885)) (.fork (leaf 0xda1ac3184b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x17627c4d81b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023e4788e1)) (.fork (leaf 0x16e2d459833) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x16ced229c)) (leaf 0x1171bf)) (.fork (leaf 0xda19431825) (leaf 0x1c23745089d))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b817) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1f43d83b) (leaf 0x124818))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b4558a5) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x12e05c09807) (leaf 0x1d232444849)) (.fork (leaf 0x10616f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13222442809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x9211404805)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 53 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 75] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x148689288)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1842e84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xd20c414825) (leaf 0x1c237c6e861)) (.fork (leaf 0x15626c4788b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc36851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1822844f899) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1706d95b0)) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433863) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13225c4a889) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x15aeae55a)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1c21842f821) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xced96242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ca2d452825) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x188f0a2ac)) (leaf 0x19a31442845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023c4688b1)) (.fork (leaf 0x10d19b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x4e01c)) (.fork (leaf 0x1762dc59893) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 54 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x14785e)) (leaf 0x1f23045c899)) (.fork (leaf 0x1be1fc3085f) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x13e2444780f) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1538f6)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434829) (leaf 0x119882))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c236464899)) (.fork (leaf 0x1fa1f43683d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1e22c4578ad) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x165ec4298)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c619c32863) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x13225c49887) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1f21e43a859) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1762b45582b) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x63e)) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1c437867) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746685d)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(finish h)⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14ce9228a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c237450861)) (.fork (leaf 0x15a2744888d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b434831) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1822844c891) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x176ee62a2)) (leaf 0x2023045c8a1)) (.fork (leaf 0xf21a433829) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1b22644a819) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12589a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14b8e6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c21842c821) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a885) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c234464851)) (.fork (leaf 0x105177) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1762bc568ab) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18ff182b0)) (leaf 0x1ae32463847)) (.fork (leaf 0x1da1c43684d) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746a89d)) (.fork (leaf 0x10ea1b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xc3)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 63 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1488e0)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10c15f) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a626c4a893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a29451885) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x181efc2a8)) (leaf 0x19a32462845)) (.fork (leaf 0xde1b435863) (leaf 0x11a804))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d81b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023f4788c1)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x16bed029c)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xea1b432863) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xe214426849) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1131ab) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x19231444849)) (.fork (leaf 0x1de1c43782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x19226444887) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x3205404805)) (.fork (leaf 0x17e2dc59837) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 53 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x14585a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23746c861)) (.fork (leaf 0x15a23445885) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc28831) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23d45c879)) (.fork (leaf 0x1c22844e899) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x173ee02a0)) (leaf 0x2023045f841)) (.fork (leaf 0xee19c31827) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1722644b889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x104a07) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x15deb4294)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217428821) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a2644a885) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc33837) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ce2dc53887) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18c7112ae)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1c436865) (leaf 0xb7567236))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc216424819) (leaf 0x5b036)) (.fork (leaf 0x1141b3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 55 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 49 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x153ea028e)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d638c51863)) (.fork (leaf 0x16224447889) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3344684d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc958b240))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x154878)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1d21c434829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a26c4981b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464899)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12681c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1e22c456831) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235469895)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762ac5182b) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d232463889)) (.fork (leaf 0xfe1c43784f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14e23c44887) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1722dc53897) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14f69728c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe1842f857) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c234450861)) (.fork (leaf 0x19a2b446885) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1151cb)) (.fork (leaf 0xe21a428831) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x179eec2a4)) (leaf 0x1822c450841)) (.fork (leaf 0xf21a432849) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x14c868)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x380400610bc17028020) (leaf 0xf21d434865))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a25442815) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc34859) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f47a87d)) (.fork (leaf 0x15a2ac5188b) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x2b9)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1c43786b) (leaf 0x11c808))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18a25446885) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 57 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(start h 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1576a754c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc217c2c821) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a626c49883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1be33c6388f)) (.fork (leaf 0x10c175) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1121fb)) (.fork (leaf 0x16a2b452825) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x184f022aa)) (leaf 0x19231442845)) (.fork (leaf 0xf61bc35863) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x114a27)) (.fork (leaf 0x17626c4581b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762d459893) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14f8ee)) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea19431825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x108a0f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x3a05406805)) (.fork (leaf 0x16e2cc4b837) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1448d8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21742681d) (leaf 0xb21240c809))) (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x19623c45883) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21bc36869) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1706d929e)) (leaf 0x1822fc588a1)) (.fork (leaf 0xde1a433863) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644b895) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1622b45288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15a6ad558)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1c21842f851) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1d239c718a7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1181fb)) (.fork (leaf 0x1ca2d452885) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1887092ac)) (leaf 0x1ca33462845)) (.fork (leaf 0xd618c2582b) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a458871)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f636c698cb)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x4c018)) (.fork (leaf 0x1762dc598a3) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 48 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x150e9a28c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe1842f81f) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744680d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x153876)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf21c434849) (leaf 0x119802))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3605009912c25044018) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1822c4578ad) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1656c3298)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a464869)) (.fork (leaf 0x13e2644b893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1f21e43a869) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f46e87d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2bf)) (leaf 0x1ae31c43847)) (.fork (leaf 0x1de1c43786b) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(start h 7 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x14c69128a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x2023846e861)) (.fork (leaf 0x15a24446885) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346584b)) (.fork (leaf 0xe21b434851) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1822844e821) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1766e52a2)) (leaf 0x1822e458841)) (.fork (leaf 0xe21a433829) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422644a819) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3a83d) (leaf 0x12581a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x14b866)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c21842c851) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23c4748e7)) (.fork (leaf 0x13a2644a815) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2384688c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1111a7) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x158900)) (leaf 0x1ae32463887)) (.fork (leaf 0x1da1f43886d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3043085109211421841802) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x43)) (.fork (leaf 0x1722d459895) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 56 5 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1546a1540)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x10aa13) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625c4a893) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1f43c875) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1816fb5f4)) (leaf 0x19a32462885)) (.fork (leaf 0x1d21a424829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1762744d81b) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023f4788e1)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x14e8ec)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xd219431825) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13225c43817) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc214426849) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1121ab) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1d232462889)) (.fork (leaf 0x1de1c43784f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3185309611021c41006) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10a20c02803)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(prev h 46 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 59 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x149e8c288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1842e81d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c237c50861)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc34831) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844e899) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1736df2a0)) (leaf 0x1822fc50841)) (.fork (leaf 0xde19c31827) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1b22844c897) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10317b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14a8e4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1c21842e859) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16a25449885) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233464891)) (.fork (leaf 0x1ee1e43b837) (leaf 0x122894))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023f47d87d)) (.fork (leaf 0x16e29c51827) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1578fe)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b886))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744d88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x5a034)) (.fork (leaf 0x1111b3) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 55 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x15369f28e)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1be1fc2f857) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e27c4780f) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ba3346288d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x120890))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c62cc538a3) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1762744d893) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1c23644c859)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc708c1)) (.fork (leaf 0x1822c456831) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1686c929a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1d62b45582b) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d2364648c7)) (.fork (leaf 0x1de1c437867) (leaf 0xbc571238))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1c237c6d85f)) (.fork (leaf 0x12e23c44887) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 58 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [99, 108, 116] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1468dc)) (leaf 0x1f23045c8b7)) (.fork (leaf 0x1be1842f85b) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x20238468861)) (.fork (leaf 0x19a27446885) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x1e21c436831) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c230450821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1528f4)) (leaf 0x202304588a1)) (.fork (leaf 0xe21a432829) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfa1d43683d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x17e2c45788f) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1626bd296)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a885) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1131d1)) (.fork (leaf 0xf21dc3a859) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762b4558a3) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x2b7)) (leaf 0x19231c43847)) (.fork (leaf 0x10616d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3846e89d)) (.fork (leaf 0x18a25444885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x73)) (.fork (leaf 0x1ea2d459895) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1576a7290)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2c851) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xe210418829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x10a175) (leaf 0x121892))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1558fa)) (leaf 0x1ca32462845)) (.fork (leaf 0xda1ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x17626c4981b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762d4598a3) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f86e)) (leaf 0x118a2f)) (.fork (leaf 0xea19431845) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x16e25c49817) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x124898))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1622b45588d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x10716f) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x112a23)) (.fork (leaf 0x1be2844f88f) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226448889) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11221404805)) (.fork (leaf 0x1ee2dc59897) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1842e81d) (leaf 0xd212414809))) (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x19626c4788b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xe21bc36831) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c23045089f) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1508f0)) (leaf 0x1822fc58841)) (.fork (leaf 0xee1bc33863) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22644b895) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1da2c45688d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x15b6af55c)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xc21742c851) (leaf 0xc216428849))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c718c7)) (.fork (leaf 0x13a25449885) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16e2bc538a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x188f0a612)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfa1c43686b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023c458871)) (.fork (leaf 0x11519b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f636c6989b)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12781e))) (.fork (.fork (leaf 0xb215424819) (leaf 0x54028)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 61 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1478de)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ca38c51863)) (.fork (leaf 0x13e23c4380f) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc8589310))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x17d6f32a6)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1d21e438869) (leaf 0xb0559232))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23846c899)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1822c456891) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x14d86a)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c61ac32863) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10e1e9)) (.fork (leaf 0x16e2644b893) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1f21e434859) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1d62b45588b) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3384f) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3744e85d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 58 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x14d69328a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe1842f85b) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c2364688a1)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346584b)) (.fork (leaf 0xe21b428831) (leaf 0xc458123c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c230450899) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1776e72a2)) (leaf 0x1822e450841)) (.fork (leaf 0xd219c24829) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622bc5588f) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1616bb296)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c218428821) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225442815) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234464851)) (.fork (leaf 0x106a0b) (leaf 0xd259d244))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x2b3)) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43284d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x115183) (leaf 0x128820))) (.fork (.fork (leaf 0xf216424819) (leaf 0x64048)) (.fork (leaf 0x16a2cc52895) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 56 7 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1566a5290)) (leaf 0x1762cc5589b)) (.fork (leaf 0xc217c2e859) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16a29451885) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x181efc5f6)) (leaf 0x1aa32462885)) (.fork (leaf 0xf61b435863) (leaf 0x11a884))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2023f4708c1)) (.fork (leaf 0x16e2d459893) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x16c6d129c)) (leaf 0x1101bf)) (.fork (leaf 0xda19431845) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e2644b817) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc778df)) (.fork (leaf 0x1161ab) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1d236464849)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x14227c4d88f) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444885) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5209404805)) (.fork (leaf 0x16e2cc53897) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(inc h 47 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 59 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 53 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 100 [108, 116, 36] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1458da)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c2374688a1)) (.fork (leaf 0x15a2744688b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e21c437851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023e46c879)) (.fork (leaf 0x1422744c821) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee05be)) (leaf 0x1822e4588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x10817b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x15e6b5294)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c21842e851) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x18c711620)) (leaf 0x19e32463847)) (.fork (leaf 0xe21b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x5d03a)) (.fork (leaf 0x1161b3) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 55 7 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 49 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 62 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x153ea053e)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10615f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1622844888f) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1e43a865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1548f8)) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a424829) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1762744d88b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1ec3785f) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1696cb29a)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432863) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2644b887) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba354698c5)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xc214427849) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x19231c44849)) (.fork (leaf 0xfe1c43782f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12e23c43883) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1201c02803)) (.fork (leaf 0x17e2dc598a7) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(prev h 46 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 100 [99, 68, 36] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x14fe9828c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1be1842f857) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x20238450861)) (.fork (leaf 0x15a2344280d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e21c428831) (leaf 0xc6585308))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1151a1) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x17a6ed2a4)) (leaf 0x20230458841)) (.fork (leaf 0xf21a432829) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3345686d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1b235464899)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x14c8e8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x19231444885))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e43b859) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2ac5182b) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x2bb)) (leaf 0x1ce35c63887)) (.fork (leaf 0xe21bc3584f) (leaf 0x11c888))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1422744681d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x7c078)) (.fork (leaf 0x1ea2d452895) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(start h 5 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x157ea8290)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1c21842f859) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1e43b867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1141fb)) (.fork (leaf 0x1ca2b452885) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1857032aa)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023c4708c1)) (.fork (leaf 0x1762d459833) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x16f6d729e)) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xca18c22825) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e25c43817) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x10a16f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1151df)) (.fork (leaf 0x15623c4688b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x9a11406805)) (.fork (leaf 0x17e2dc53897) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55e6a881579a92055e6a5815782ae05763648bc482b336540accd9302b337640accdd702b3341c0accd0902b305640aec6cb1789003e0a9800f801e37520a9cdc702a703f46e4400f801e054e0a28153802a054e6e181539b8a054e6d681539b5e054e0a9815d9aa605766b9815d824a05766d2815b9b26056e6148d94824b04946c541539b5e054e6d681539a92054e60f8d4a802b051400ac0151ab105160a28153827a350a0a2c14502a704d46994145827605160a28d22801f04bc007413b825e04ee09d8d10825f04bc0a9c14719f904be097815381ea054e090815399d2054e6678153997632d2007c00f02a704ec0a9c14502a700540a9c13d02a704d40a9cdab02a704940a9cd8b02a736a40a9cd9502a7364c0a9cd1102a7348c0a9cd3302a7350c0a9cd5902a735cc0a9cd5302a735540a9cd4902a7352c0a9cd4102a734c40a9cd2102a7343c0a9cd0702a734240a9c15d02a71b3c5e24125802a04960978125828e049609d8125828a049609a8125827a04960378125824a054e0a781539aae054e67381539ae2054e67e81539b1a054e68881539ada054e69181539aa6054e6998d42802b00540a9c13d1a89005600a8153826a34d200ac145002b00546924145827605160a28d14827704ec0a9c14719fd04ee097813b827633b2097c0f5025f04bc66840f5999203d607a8cca829f35ec0a7c14f1af1003e0078153827a054e09a8153802a054e0a28153828e054e09d81539b1e054e6c881539af2054e6bd815380de054e6b88153824a054e6ab81539a8a054e69a81539a4a054e68a815399fe054e675814f99ba053e6028cde824b35ec092cd79024b3524092cc1d1a9501be6bd806f9af201be6af806f98423582007c125001f0514007c015001f04f4007c135001f051c007c12f001f35d4007cd77001f357c007cd61001f01bc007ccff001f3454007cd25001f34d4007cd45001f355c007cd59001f3524007cd4b001f350c007cd33001f348c007cd11001f33f4007c00f029f33440a7cce7029f33740a7ccdf029f044c0a7c6851785003e664800f801e332a037c13b00df04bc037cceb00df33b4037ccdf00df3344037c06f19950496092814f827a053e09a814f802a053e0a2814f828e053e09d814f825e053e090814f9aba053e6a2814f9a6a053e692814f9a2a053e67f814f99da053e669814f996a32ea0a2c147028b0514680414799ea051e07b8cf6824b04f4092c1251a8d04f669c813d800634ea092c135024b049469b41359a5204d607c8d2a824b0054092c1251a4d00560a78015828a005668b80159a32005668380159a02005667a8015802a33da092c125026b053c68d4125826a04960928d04826b04f409ac13519e504f60a3813d827a336a0a3c153028f051c6634153a1c6054e8708cb2829f04940a7c1451a05049609a8125824a33c209ac13d026b04d466c413d828e04f609e8cc4828f43840a3d0df196105160928145827633ba092c135024b049466b4135827a04d609a8cc2827b437c09ed0dd195d04ee092813b825e3352092c135024b04946604135a1ba04d686d8cac825f0494097c121197d049686d8125a1b232aa090d0d90243435c654411fa12e047e5ed90908017002c7a8411d80163d3a08dc00b1e9904660058f4a822b002c7a4410f9e8e002e5e98f4480130024005cc5b0015042e004810b98b2002a003c009000f315c0054005800a001e629800682130014084cc51000d041e0028107989e001a081c009020730cc0054003800a000e60c800680030004001cc13000503fe00080ff9822000a07ec00101fb303c00140f9800203e6606800281ef000407bcc09000503d600080f59802000a076cbdd01db2f545f640e997b603a65e98bea81cb2f54072cbdd17d1037e5e980df97b62f9a06eca770015036e53a800a81b329ac00540d39496002a068ca470015033e522800a819728f400540c9801603265158008818f002c063ca250011031600580c594460022061c9c1000d03064dd8006817f262400340bd930e001a05dc983000d02e64bf8006816b25e400340b392e6001a058c971000d02be4b78006815b25a400340ab800e02ae4b280048153001c054c9610009029e00380a792ba0012052c93f0005028e3cf8002813f1e5c001409b8e62002a04cc72f00150256396800a81271be400140918c82001a047c63f000d023631e8006811718ec00340898c72001a043c637000d021631a8006810718b400140778c0a000a039c601000501c62ff800280df17ac001406d89860022035c4c1001101a625f800880cf12ec0044065896a0022031c48d0011017e245800880bb121c004405b88fe002202cc47d0011015e23d800880ab11e400440538012014e235800a80a30024028c4690015013e1f68004809b0f9c002404b87ca0012024c3e30009011e1ef8004808b0f740024043875e0012020c3ad000900fe1d38004807b0e8c002403b873a001201cc397000900de1ca8004806b001401ac38f000d00ce1b4800080630d94000402f86be0002016c231000100ae0e3800880530714004402783860022012c1c10011008e0df8008804306f4004401f8326000200ec0c70009006e05f8004803302e40024017812a000200ac08b0001004e044800080230214000400f80aa0002006c0450001) (ReplayFast.packedGroup 6 0xd9634f8bc283eb07b410841e383c607d60fa80e886c7129c5ef43618bbe2f021afc31306b10d6e0a3815886b32e545f04355879611621a9cf5306a723147aa435191662f021a7c667069f19d4072434b972e2f821a1cbcb068722a41a1c8270fd10cf65c88be086771c2c5e2413f827e0cee0a480de8673252419cca55159507b60f6833983be03a219bcbdf066f0c7c19ac5430ad505d65e8817582ea0cd60d28335914e0cd640f8bc285ab0b5419ac85b179d01f634d807d80fa0cd62fe8bd686632f44198c2c506010cbe4ca832f933e03920aacbb502ab2a345b5415182a205560aa80de80272f64009c3530027004c1ae432d83ca0cb60f58be286530d6c194cc4306ad0c9e42c88a6864b192c192c7bd0fc508365e3820d80b2083624f820c82f72f140bdc17b064b306c0be432397820c8e2f3832398be1782190c35317b10c7e40f831f97860c7e1e88bde863b1bcc5e2431b96520c6e2c28be0863314c42b443178e22117a18ac35517b10c4e2a58bde8307060c5e243118d4a2f0a186c26f061b1efc186c249179d0c162b58bde860708ec5e342f984762f1a17bc2a5179d0bce3d48bc885e32f84178c2c505e3150c0f942eb93320bae4c680e485d305e45e240c981aa032606680de818b0324062c0c505d313c4174c2d317c1049e0938bc285cf0b14173c2b705cf0b1c173cbe105cf2f3c173cb2717290b965f082e5964e0b9642c82e597422e52171c33717ad0b865e282e18de20b8663586f285b72a9416dcaa101d90b5e29987e085a72acc169cab701d90b365e382cd8476082a165ca990f150b265e882c9977e0b263d488a2857b1eac105cbc70417129410542bb8f460aee3d38be485732f0415cc61b055322cc2ef42a386ea148214ec2df04d50a6e1058bc685332f2414cca8f05331ea43c5429793c6093a147c28f1ff50a361469058852b0a3c7fe4293851e3ffa148c28d20b50a3e7fa828f82123fda146d053051b042c82a423d8ec608f2141c2c50505097612e90128517097480a428984ba405a143d025050f10948134285a0f60a16278907c8507150c135428189ca0a0626e80e884fb2164454427b909a2f3a106c20d178d0556359815582aa2f3a13ccbd104f31c2c45142778a5609de61a852484eb218445442698e16228a132c9c904cb274c072425da01a0976002900e84b32b7c5e5425797a2095e0d982fe84ab275c127ca9916d507ee0fd87e0849b273c126c9df01c9092e05f824b8176092e162824597262f8211ec75b01d908e63d987e6846b2f1c11ac209046b082c11ac021046b017c07442338c3624ba118cbc7046312bc118c079041108be54d822f89aa2f62035c06700d701ac29441ad835a08be3878bc4845b117c116cc4b08b508ae552822b956e08ae25282298a5208a66268522844f02ec072421993d2039210bc0d7042f07ec3f04215856e085616a8170841f1d74107c76701d9081e5e882078476081e0d982058602081661d82fe840712945e342018e76080639980ec83fb100c22e41fb8e7a2f220fcc5cb17c107de08580e880fb2f0c03ec07d03ef2f040fbc6550d3507ce2e48be083e319543f041e997a207a60ba88a2835f06ac0d7c1af03cf228c5e841e1a1aa4392000c0011f9d07760008fcc83af00047e541d580023f2207fc0ff1d09074e07f8e8283a303fc74041cf81fe39fa0e6c0ff1cf9072e07f8e7a801f003c7094111822237ea0e4c1111bf1071e0888df6838b04446fa41c3822237ca0a9c1531ba507060a98dd0837f054c6e741bd82a637320ddc1531b95005600a8dc0836f00546df4145828a368a0d8c1451b4104ee09d8d6a835304ec6b4416782ce353a0cec1671a9904f609e8d3e833704f469e4135826a34ba0cac1351a5904be0978d1e82b30564686419382b2342a0a3c14719f506460a38cf881eb03d4667418f81ea3332090c1211975063686b8ca683172f54463418997ba1f1a0c3cbdb0a7105de5e9832282eb1c640bac1a7178505c64548bd082d3150c0b4c7b302d31efc138403d88b200f601e845c82cb276c5b5412589c6049627580e880033f0c000c0011f8903fe73b80ff81fe39e200ac145002b369c00ac0150249051609d8145828a059200ac145002b00546b9413b82ce04ee09d8d50828b04ec0a2c1451aa9059e6a481679a96035e06b8167978a059e32e8bc081af035c0b3cbc102cf195c5e141659ade05966c381659b1205960378d68827704ec0b2c13d1a8104ee09d8165826a34c209dc12f027704ec690412f82b204be0978d0e82b3341c0accd0902af2f040abc61f1791003e088800f801e37f2088cdef0223040c6f8400f801e044600a8111828a04466f581119bae04466ec811182c604460ab81119b1604466b881119ae604466af81119ac204466a981119a9204466a58111822205663418bc282af054c0abc00f02af04bc0abc13b02af04d40abc14502af04f40abcdeb02af058c0abcded02af374c0abc15d02af36fc0abcda502af05640abcd0f02af34840abc15702cb34c40b2cd411aa9058e6ec81639bae058e6bc8163984a35ea0aecdd902bb375c0aecdad02bb30bc6d74157825e055e09d8157826a055e09e81579bb2055e6eb81579b4a055e6d381579b26055e6ca81579b0e055e6b7815782b2055e68781579a42055e69881579a82)) (q (ReplayFast.packedGroup 6 0x3d41ad41e1a1a207820c6cca30319047e1c7811f823e0e42145c28b07810a26144839685170a2c1e2428985120e62145c28b05210a26144828c8517411c1e34289a08a0e6a12ec25d07a5090612083d483a7074c1ce425d851e0a22120c2410515074e0e9825c851f0a3c8054241848240220e9c1d3200d0a3e15f82928483090414a41d383a60a3a15fcfe707b509067f283dc83a73f8c1cf410f9e5e043a0e8c3e30775073e1f283de839b0f9c1f041cb883a10320e1c421057d06ee20481bb9dee104a0cececd084503fe07f83bc8337074c1f8419583a210120c9c1cf085506460e6842e831f09040c7ce610395059e6ed81c2827b36c40dd412f825e059a09ac135033904be097813c826b063c0cd412f825e04d20c7c195031f34740c7c193031f33840c8418d831e06360c68cb886370c6c1ca43cf879e0fbe1d48bd686f70dec5ef434386862f421d8c73f076101f603e8bc2864b0c945e54175835605d211cc2391795038606b80e0865315a45ef4045808a2f12023c047178903de1948bd8800b00141f7409781ee025a14fc29f179d12ae4538bd0894f1e445e444a18f1a2f2224bc78f1791124e4558bd0892322945e8448f90962f3a246c56917bd122e5c78be089132e345f0421184222f1a104c209178d121e4278bce890b1f9c5e544838fca2f2a240c6ed178911fe001864288fb04244c5447b91fe2f5a0cbc0fd032d0a861508bce88f324145eb412d800e28ea07cc12d178502de07c80b686030c045e84307860e2f4223bc56f17bd0bfe17f8bd088eb1e4c5e444738dd62f12238c5e7178111be2f28bc082fb05f45e2412982522f0a095c12b178504c60988bc288db1a6c5e1446b8d462f0a234c7e31795119e3f08bca82ff05fc5e2418183022f121abc35717b10d761ae8bd888cb1a845e1445b92062f5a22bc8fd17ad113e47d8bd6889b0de4290407b80f611362fc8bc2889724bc5ec444992a62b2a223c0e7088f03c406f4445820e25da220c2b708830b14220cbcf08832c9c5f0443f957610fe55c8be4875b150c1d6443b978e10ee252820888732ecc0b24437880210d61bc845881eb03d4671424184823a2a217c2411d1910ae1208e8e88533b8c77444259dc63baa211cee31dcd10867868f10883b3c3478944139e1a3c3a15fc2bf1e41103615f8f2288130afc78f439f873e3fba1cec39d203d0e6e1cd904e87330e648314397872e41b2202c2411d210fc61208e9287db3b8c77643eb9dc63bba1f4cee31de10f9e7868f1487cb3c3478b43e39e1a3c621f0c2bf1e490f7e15f8f2687bb0e7c7f843db873e3fca1eac39d20410f4e1ce9022878f0e6c82843c5873241921e0c39720dd0ef61208e9487770afc7944393872642fa00ac0151c1d0e461c890a0871f0e3c855400f801e38a21dcc76b07731d7c07643b597960ed61d383b58fc20ed633080e487670de4231402d8a4200b6294802d86da00b60168be2876322e41d8ca8914750a9609f82a4875f196c5e043ad8ada2f7a1d5c74307571cdc07643a993620ea61ea8bc2874f2f2c1d3c7e7074f021c3f043a593a20d3a1d1c9e307472a2c5ba43a195162f621a2c1b308b10cfe043827a836f02240dbc08b04f5058e3d987e882bb1aac0aec6b101c905662f18bc082a72f7c0a9c4af0ad1053e19f814f868a2f8a023c047029f013c0c04045808a053e0268180828f1e2c5e44121979204863ad87908223053406f406f80de360a007c00f002b044400acbc1002b048400ac13b002b059c00ac13d002b04d400ac12f002b056400ac147002b03d400acce3002b337c00ac015029f2f0c0a7c5f919b900560908015827600560b38015827a005609a8015825e00560ac8015828e005607a801599c6005666e8015802a053e6f3814f9bae053e0d4814f822e357a090c121029f05140a7c015029f379c0a7c1631b05048600a81219bd204860e081219bce04860ae8dba80df0484037c06f029f06a46c24121829e048607a812199c604860a3812182b204860978121826a048609e812182ce04860378d6481eb03d4090c121196900560a98015802a06de0d881b79b2a06de6c981b7836e0e866d683a1985236ba120cbc704833a1c120c2411d110afe1d082bf979e0afe1d182bf97a20afe78e82bf857e3c6a1d0c3a1074b2f841d2cf1d074b21c478d43a39e3a0e8e16a8f1a87433c741d0c2df1e350e7e7f4839f820e3faa1cec39d073f2f141cfd01b073f102c80c439da0360e764f39018873741241cdc00720950e6682f839986c641721cbd067072f00248344393a1720e4e85d839387260e565988bce872742ec1c9c31b21710e4684c839184b2426a1c7d0a3071f4294189438d880e0e362058b6e82f303a40bcc28102f3124c291403d850207e201ccbc5007305f401cc1790073305c01cc4590073117401cc03d007300e41c6c04d01bd0e2e7a9838b916a3d521c4cf6507133d9c1c4c8db0713233c5f2421384260e261048389893607b206ec0eb01bb03bc5f140d9870203665eb80d986f203665ec80d9870a036606c80dd81ba0e265e0838991660e2649a83898c3a2f221c3c61d17810df600280e486f715bc1bdc54306bd0dde3f48bca86df432c866436b8a8615ba15dc8d30577232c15d41f583ea2f1a1b4c9e316dd0d9e5ef836787a215aa153c2a7179d) (q (ReplayFast.packedGroup 6 0x51a28dc44116e5146611e85198f86121a28ac1010489144e1bc8bd8884f2a04213ca9301d9065e2138196868f3e641a3c3471f2d11ee46b847a8897010413742278116089e05c80e483c7385c0f1c1e31c29030e0618226805f22cc2254017862a005e1908017802e00be0178be2829f03bc0a7c0eb029f053c2234511978a1446072851182ba1446323831c89cf11045b844df89ce137e26f80e88a1f0d6c750450988420e4a280cf530a030c3c7aa44fd8f562f2227dcbc509f704fc0bf44f9978a13e630c84f98c9a11ca278ce4509e30ee4721420f8c22083e10784a085c72f5c171c37505c50bf617e81e689d73374275c07b19bd139674b84e584923a6226ccf9909b33e5c26cc4d909cb24345f241ef9c2e07be0f78e148433195410cc5f708d904064f7821881f7040407dc0fb01bd138e08182d2896f0e0425b44bb894e12ee09084ba89b7365426dc14b1b2513667cc84d992323e5a26bc26f09af018c13942f385e62f2a262c2db06bd089e044822684d707b413544b7870a12de1bc84b797b212de5eb84b78bee12de459844e85e7165c179c4c505e70bcc25bc4c5096f1c5c25bcbdf096f12dc26bc70b09af2f1426bc40709af31d426bc71909af0ec426bcbd709af2f2426bc7ab09af2f1c26bc4a509af113426bc52109af0e1426bcbc109af2f6426bc65509af22cc26bc61d09af2a6426bc44b09af2da423344c58e2e131625b84c58e16131663a84c58e3213162628bc089ab409426ac4b9204d134e83e84d385a641ea262cbc9098b2f14262c407098b1954262c2cb098b2f64262c379098b00e4262c157098b051c262cb6708cd0b2e30e82ca85530aa45e044c381da130e3dd84c38eb6121a260ca9916e90aa62fb82a88533187414c44bf869612e64fd84b8897b41f425ecaaf20f50f661ec82e480ff2f1c03fc1eb00ff01fc10444bb8ec603b225cc9f501c912de5e484b78e722f02025c04b01bd12d633280e489673e64259c9131f2d10967bc84259eea109621284b289530e04254c4a90a4112ce7c784b39f1612ce7d284b39f4212ce1f684b387d612ce7ed84b39fb212ce21584b3883a12ce81d840887cf1524182439d873a2f1a1ecc2db17c10ec61c08354873b07b4108407b80f62f021ccc09101c90e5e1ec8bde872b3e0c7cf42bf9f063e6a0ddcf591ed5043e0878f70826b3d647b8411983760462097c12f02690a560dd813485273ad41ce419d9d6a06720c7c18f1d390a467188e48838b38c472741c39c0a386a0b3ce051c4104f609e816683230f9c087c10f022b0454097c1c3025f0e64097c397025f0e54097c191025f0afc097c295025f0a4c097c291025f04bc0e241bd94b60ec2097c13b037903d607a812e835303d40d4406f81ea01ba217c0f5085d0f9e07a83e6821f03d4087411581ea04520e1c0f503850e6607a8398872f03d41cb439581ea0e520c8c0f503210afe07a82be852b03d414a429381ea0a4a148c0f50521071607a81c4837b03d40de413b81ea04ea258ca010d8d12b655e88c888672af43ba42ed85da14f2218c2ed0a010cae176832a828b10cc218410d88660432071c43301c50206219808080df01bc0a2442f80de36720d4c1a9085d04be0978d98885f04bc6cf413b825e04ea1c9c3932189047e842811e881b42142064421a1061032145c28b20f11026204907884bb09742104405880a1082215c25d206110a6202903080033eac00043f19f560fc2212cfa907e1108e7be8f9287cb3df47ca400b80163d8a1e3c3e51ec507461e381d087bb0f1c1ee43c5878a0f72147cead1d8907067568ec681ff396c07f400f801e38fa0d8c1b1038105160a2828e825f04bc6bf4413a19243320c6ccb503190a261449076848309042094421848240ca20ec2412059074e0e9902a8827074c817412f825e3592037c12f00dd0e4e85a8392823f423c08f440da11a047a145d0410515102681f828a84bb3f7c12e44059fba0972000cfc100010fc67df800083bb3ef40ee43ed9f7607720ebcfb903ad0fae7db81d683ab3ed40ea43e99f6607521f3c3e71ed9043e0878f5a87cf043c7ab400b9e86002a1f2cf410015047679f811c87c73cf408e411b9e76046a1f0cf390235046679b811887bf3cd408c411587be045209acf310229043e09a810e87bf04d479941d19e1607421eecf0903a1073e78381ce87b73c140e741cd9e0607321eacf010399072e77f81ca87a73bf40e541c387a6070a0ddcef9038504d609a81ba87a704d477d43c79dc20fa21e2cedf07d10f0676e83ea877b3b6c1f543bb9db20fb21cfced707d90e7676a842487373b4c2124399873210a20cececf085104d609a819c87333b4409ac1351d650e5e75b8135826a3a6a1cac1351d3d03fe73980fe833739c40cd43919cde066a0cace6d03290e3e7358194832739a40c9435b9cce064a0c8c35b0321063e7318190826b04d40c7435b9cca04d609a8e46857f392c09ac1351c5d0a567198135826a3862149ce1d026b04d47014291826a381a0e4cde50391071e6f081c6838b0a440e241679bba071209ac13502cd0a4609a8dde838336f40e0428f9b7607020dfcdb9037d0a366db81be837b0a340de413d9b6606f209ac13502790a366da8135826a365a09dc1351b3501be09d806e835306a403741359afa04d609a8d6281eb) (ReplayFast.packedGroup 6 0x183e257860f879612321c5c0b307170e2c5ec460b84b2182e2ca84fd86362dca121c4fd0487090c5e8460983a640f2303c1ff0261181654e8605951a148216fcbe105bf0b7c0f9454597b215164eb85448c0709545ec460184ca2daa2fdc4fd0bf708ec0f342d197960b4606b82d1837a119a016c2d10059126e2fd8bc480a3014424dc49b0b7509de26e8277899209da137cf7f04df15a40dd401d803a09ba2ffc157028d0cfe54c833f939a2dba0a0c4c90b210216042833e8223050408845fd83ba17f612e85fd9fb217f61f585fd83ae17f62b08f9c82b727340ad45fb830217ee61382e88007107c001c41b000712e4001c00301bd07c639c81f08897010c22545f3884e17ce07685f396462dca2e6cbdf0b9b0f44246423397b208ce4598232885717345ef43598a7a10aa00dc01b01bd034e06880d381a60d622f8cbc90be3177c25045ef93b62dba2f3cbc50bcf1c442f345ed9742149a2f5c5af025100fe246803f807e11da2f4c25908ed128e4ed8bc486eb0dd4251c4a30a55179e4ed84728b0736542c1cd930b07159c2c1c151179d072e1e981cb8396160e77a8583833a160e2f185828b670a2484041c7838e16ca28cc519179d178e72285e38eca390a12ecfdb04bb09742f1c41d0bc517962f38f668a33146407641b1951a06c654e81b1978e06c62f281b183622f7a2f3c8d91ec90c3e1fd845883172f5c0c5cbd903170c3c0c545e5953217961bc8bd8816702cc5e045e3a07610222f0c43b0bc3016411a451597c2145659385148bbf1ce45e045db9796176e39c85db8cb611a21d4c3a90609176615583fe8a730b1429c44e59d2e139674c84e589ca17663df8bce8baf39142ebce430bab1d942eac225179d06c611d81b08ba70d5c2e9c35d0ba7055c2e9c3610ba722f45e045d18a8e11da2e7c2c50b9f2e7c5f045cd894a12322e5d03b0b9710342e5d03905110a168438285850a10822e4cf670b9323547b245c78796054a2e2c4410b870c1c2e1cc2b060103ee33480fa87ff0adc184437d95322f620c1c18306fb0ffc09f40fb8cf203ee1be80fa8b7f21642dec54317c112662678499893214822ddc5230b7714842ddc4cf050116e623985b981120c722c5c2c70611157e11785208a03134422644eb85be13ae16284aa8857255c215c95308b110962528bc6882f105c22f421984322f0a120c55f0483162c21241c98b1607262af842a8323162c12041158a020456275819081ff140407fc4eb0229003e00780fe81eb13ac07a41a989d606a209dc4eb0275059e280816680df01bc0e4442f89d610ba202c58b0809043e280810f89d6043a12ec58b04b90a2e2af828a838714040e144098abe1022144c55f051110a62c58428883b162c20e41d38b16074a097c4eb025f140409745b38a023822205c5011c15005600a8e268743100c1d0c3a1081516c624285b19072129a205c40b0b63101c5b54089811216c606080e48b5f01ec5e3421585be08565f0821590b2085610a8bce80bf151c02fc05f04e116b632785ab902a120a2abc8710aaf21641804185978a06160be81858aae06122d4c23b0b230de40d8458f8ec2163e3aa8be48b1b15145e04445915e111215fc561057d06c6252852082b72cbc5b7400f802a003e716800e80df13ac037c06f02b736bc0adcdad02b7056c0d845619f5a15862b08fae8b1740042c5c3cf2005157e839855f845e41c200ac0150a032f04280cbc90a033804280c7411bfd13ae2758bc6836310bc0d840b38a0202ce2af8bd6815f02cc057c0af06c116261e8857a802f03bc00bc0eb002f111c00bc03b002d161e6af858781f63582152c2a5179d161610f8bce807b00f45f045838522063a137c01b04dd160618a858198820d5a2bdc403086915de2518bd68aeb08f4247c48f0aeb023c243408d811a15d6048827a8ae32f3c2b8c23d090d10461df80de87f30fe4208c411088d15be2a382708adb18642b6c739028d156624f85588a1707e4285c50b060915ae5e2856b8c3215ae32d84728547128c15144f1a0fa13c6271907a88573de4215cf8f08573e94215c3ed08570fc4215cfdb085710ac278c42509e31024278cf5d09e340ec278c3df09e31074278c3d309e33f64278c39b09e30fac278ceb909e33e84278cea109e33e2c278c35b09e33dcc278ce4d09e33d9c278cf6509e3236427844e389c604922b4cf670ad331147b245679b2a159e3598d928a1f0f4c287ce4d0a1f0e6c287c50f1d7115962a0856593b611622b1cd5f0ac703cc6b045619f3215866248f9686470c8c2b0c099094115165ec85458c3a15122afcf530abf22f47aa412d94b604b645c812c8abb3e642aecf970abb0d342aec34117c5156624a80e88aa32f0c2a8c0790aa1033e067833c8987130c5e740cf819e09122abc14d019115562a78555827e05f21dcc157077315041dc45539ede3e1a1dcc6e905d107de0fb83b8830b0ba40c2cc29030915461eb81268a9f0fdc2a7c40f01bd14f64a4853c8a9b111c07c454b964e2dc22a2cbd90a8b251c017454193ce15064f28541978a14f62018bd88a732f4429cc23b060d14de28f81bd8e722f02003c00703790dfe5e8837f97860dfe5e3837f8476095a05bc8b7088901d61bf807580ea02da299c09d0a6702845f14527964e2dca292d0250a4b27cc813451f82ae)))) (q (q (ReplayFast.packedGroup 6 0x1a9629486a597b21a9611786a48d7f099435fc6bf01c91b2e27786cb89da14ca20bc3f5082d1b260e386c9851a1b260df86c99b5e1b262b380f487d70fac34746c7827a070a362cbdf0d8b12942e6454d8a9a2f0a30fc61f179d1b0e26482348d7f2c945b845b18b622dca01bc477006f00dc18246bb97a21aee38b82c88d6f357c35bc0fb1ac118be3178bd08d6b2f4435acba104f91ace1238272807b2f8401ec4cd007b131c01e451597c214565cf85148b9710742e5c1d30b95010e0d28042892704d4249cf8d092702cc1f4cfa707d30004272402b990e124a014c029005700ac15341f990b207e21b7c3e90d390cfe592833e850b0a141b741c987aa07260e4868187c21a4a1c4cbd707133dfc1c4c3890d0118be38b862e8d5f2f7c357c5430bd11ab611d85c28d573654355c1111b251a067c586808d4b275c322445b86f2126210dc22304350d6e1ad86a085770aec22d46a381ea04f233bcba10cef2c9c2dc42df9abe0b7e33c8d60809f0134027c04f05bd14fe2a18304807b00f429fc53f01d119b61ef869e8437086c5f146558caa364a32fc291031d171e2a185e88b03171c5ef450f97be143e1e58580885320ac24243538d3219b2137c3530a1d02ce059826e838f19dc0e341cb86a6072a0e4c3530393197c0e4411586a6045633b81158166045207fc35301ff19dc07f413d8cee04f2005c0b3001506ee05981ba880b197c202410f86a6043e33b810e826b02cc09a43c78cbe10a2097c353025f19dc097428f81660f1a0c7c353031d003e007828f86a60a3a0e0c3530383003c0e046a186a63a8234fc0b31eb91a7632f8fd6802b005472a406f80de389234dc0151cad1a661a98ea48d2b0d4c754469381663d7a348c0b31ec11a3e32f8fd88d17197c7ed466f80de388a2a9c5c90aa519566ca865589b619ba329c6551781060e0c182e884bb008c12ec025054d090632f82419ef209067ba82419f2209067d2824187da0906000824184ba090612086539fb2194e31686528d130de413b46878a8609c218ac35d062b0c54342c36d0a651a0e2b18bc28d033dbc340cf8709cb197c272467f879619fe1e784568bfb01bc2fec6770bfb0d4c2fec0b30bfb197c2fece230bfb38e42fece510bfb0e3c2fecea50bfb3af42fec39f0bfb06a42fec28d0bfb071c2fece1f0bfb38d42fece4d0bfb0d6c2fecea10bfb3ae42fec39b0bfb07342fec3e10bfb3d7c2fecbcf0bfb3bd42fec4db0bfb0f4c2fec0f50bfb0f7c2fec13d0bfb3d742fec1c30bfb3dd42fec2910bfb3e2c2fec18f0bfb3e9c2fec19d0bfb00042fec2950bfb04d42fecf8709cb3e8c2fe400f802a003e72e800e802b01bc00ace2d00290d4e2728bca816702cc1a9c35317b119f65e0867d8bee19f645c8360864f0c9c5e8467b80f60822037c06f0cef376433bc1a71bad0d4e1a98bc08ce72f2c339c7b30b590a161428392818f031c3b8466f8d7e2f3a2b4cf790ad33e3c2b4cf910ad33dfc2b4c5691ee519b675e839e8cd70cbc335c24d01c904b656d812d8e8604b2333c8bd1781132e5e484cb845e132e2658667828e199e30e8bd88ccb131c332c4cd01d1198e001845c8c732f1431cc9e30c71197e7e9865f870a3f4232ec2c70cbb110412244b189621f3a222c447088b006c2224659862619661b18476836b06d45e445b996e216e66478b72816311cc058c0b10b71195e5e486578f06195e3bc86578f0a17c2329cf6f0ca70fac329cf8d1f41191e1b1848c8c8b2edc5b546438ab6190e12f80f88c831504320c6e9030118fe0d881648a1f2f3c287cef30a1f178c28744458afe0bda126c24d08890f365e183cd834a0f361e680f88c7b15ac5e443cd978a0f3620383cd82fe0f3600d845e80870e04021c3cd0087101c22c401b809a006e021801a85fb069c17ec24305f907c60f88bca85eb150417ac40305eb101c17ac24f17b1085617a82158486085610a81708c77196c5e0458d80f2163231cc62108e516362c68bd68c6f1c2c456458197be1606257830480db2f0c036c0790255019e5ec806780ce01b60368580850316ec140c2810c6f3134294463597c218d6122863599361222319c25908cd012e020804a869f2f0c1a7c34f08c918c62b88631954a0d7a24fc49f03d918be5db81e68c5b3e04316c5691efd09ee13d8bce8c570d3c315c0fb0c5707b4139462997c218a6578862993ee18a655a84888c4f2f7c313cbc70c4f1294313c4770c4f096c108427b964e09ee42c827a8c4b216428a45f9978e17e62fb85f98bf218965eb81ad895e08220d3c1a7035b06b45e1435180f20d465eb83518b5e0d461a88360881b17dc5eb438b847a1282144c23b05fd07261c581c8823f0a2408f440b8512103200ac0151c7901be037840a8c47092423441b58e7a2f2a0d3c1a7036b2f140dac713036b06d45e841ad8e3206b60d68bd08aab15545e245c58b8a2f4229bc2430a6d083e1078bc8897712ec5e445ad8b5a2f2a03ac23f00e915b62b68bc885330a645e442cb85962f22125c2c7049514e629c8bd08b87170c5e8451f8486147a30fc249054d185e5ef8617978e185e1058617894a185e131830487fb0ff414d426f9f0e09be7c4826f84de3e021fec2630ae50fce1f983fd87fa111a30ac85905bd0ae62d782b980f20ae615c8bd6875b2f7c1d6c3d10759) (q (ReplayFast.packedGroup 6 0x2c9c3184449894a11263458449889217ca2deca8d0b7b1ea42decbb50b7b16f4307c2b10c1f183c349cbe10a7d17ce5e585f3903e17ce0f88bc08b7b14641824279979609e640f8279855609e613c849a88932f2c224c69108932f0c224cbc108931ce4224c7a908930b2c224cbd908931624224c7a908932f2c224c69108932f04224c73908932a34224c1470893055c224c4a7089315b4224c12d0893129422444e1828e13860ab84e1979613862b684e181e2138607384e18a9e138624d84e1979e138609084e18976138652a84e189c216f656585bd875216f616d85bc88931a2c224ca8d08931ea4224cbb508931234224c3050893113c224c5a10893150c224cbe1089317b4224cbcf0893126c224c0d7089311a4224c095089317cc224c2db08911a463d48691976a1a465e5869198561a460f48691903e1a460d28bc28d1f0f2c194446588ca1a3e63483108d1709642464417882e1a2e1fa868b97c21a2e22f868b8836162a31bc623054901360268637979e18de31b827b979e09ee182827b8a7e09ee189827b97c209ee28a827b8f7a09ea23cc47917ad19ae52a80ec8c6f16fc30a438f871e2f0a22bc249179d113e2a0844f8b3e2daa068cbd701a3113c068c45701a322c4068c0d10479183e5ce8526805f2f64017c61d005d157e12c855f8636157e2dc855f8c16157e5ec855f86f2157a304c4030c132f64304cbb50c132a2c1c645098a12104a020cbdf00830edc020c3050083010422f45d78c1e2f7a2d3c0e50b4f194433542f385e6169a2bac0030b150a165e782858b920a162f282858aea03920f0c28503c1104e20981e08b172c9c2c5c859048908ce5ec823393c608ca134c63704d3162c134444b88960a92037ce1f00dd161e5978b6c857f0e5415f45459c8a151672185458bae1b6228cc5bf0a3100160198004826b107414540b3826a02ca247ca03091f0404247c491091f1df424744e985ba1b2a270cbd709c329542a24285850a2f820a6c42f029b06a40a6cd95029b364c0a6c14d0b0d137e38884908813019411a43ef83862f5a151c4a5054708a4151c2a307df01e436142e384520b8e5eb82e387ae0b8e15182e389920b8a1c7c061024d0afe0eb82bf871e0afe81d82bf832207561b781d5857e07521cbc39707dd101626f840597c6101627484e0878f09641e3c36308ed0a2e304828b878e0a2a1c7c405081107560ea869c83371a6c0cd4015802a0e3a337c69b071d01be0378e3a872301bc71c41678cde38e209ec13d02cd046608c869e83bb077434541d783ae1a3a08ec11d0d21046e08d86928337066c34a438f87221a520e3c38f0d3106fe0df81c682232f14088c11102fd1ab64ed86dc8287050c5e24315862a2f62222c445179d0f361e68bc4849b029c126416382c62f2a32ec6ad17a114fe29f8bde85130b1432e41fb85122f420ecc1b503b1068612c81fa80eb068403a45198a322f42096ca85025919ee121867a8c8f0964323418784b2061a35cd0250d73000c81344e189c203a2350cf8f0d4315a47c0419383261a821f6c3ed0d150f8e1f1869087d33e1c1f44163902a058a2b7c1ed0adf15bc074460d8cf203922a9ce5d0aa72f242a9c26f0aa7072c2a9c4db0aa5041e08385619abe15866b0856185be158633480e487e32f241f8c60d07e31d84250426584ca1a8a05bc999016d00061f88001800215862b08fa48ce3123c338c08d0ce31dec23844e589aa1392320c1570c831504320c6e909350b265e882c98e2e0b2640f82c884d7151c1354075814201d213acbd104eb204c13a44979792125e24b864198c6129a25ac671096902de4e980b68a8b15145eb41f382ae1902023c265008f2cbc5b84045808a011e02381f28d472c9c5ba451982e2146663a849084832f64120cfaf048315741204327979e0c9e5f08327964e0c9e2938327864e14665b8851995021466549851994061466067851888932954224428d851a071a2a2c9530a8b11242a2c0d108f311e42a2cc5f08ad0c9e293832783620c9a1f0c61d07c320c425043df834e12420e1cbd903872a642a2419597ae065677981958cde065671c81958d3606565e781958bc6065672881958336065634a81959d8206561de819587b606561f181958d2206560d48195851a06560e381959c3e065671a81959c9a06560ca81c38d32070e75e81c3873e070e1ea81c387c2070e34981c38ad2070e00781c3878a070e14781c39efe070e21181c384de070e1ef81c38d3e070e7ba81c38926070e7c581c3852a070e7d381c3833a070e00081c3831e070e14881c383861a8e09e86a381ea1a8e6ca86a39b261a8e35e86a38d720e221a9c38f06a5154e35181c289cb13942a9c55301c91b860d386e1834612aa36ec5410dbb17fc24d46cf97c21b3e08086ce8db72f4436dc8610db7204c25546d9843e03a236bc20b0daf045c13946d5978e1b5603086d583d60a6a04bc09717c51b4e3b48e428d9f2f84367c33d0d9f122c367cb250d9f2bd4072431997be0c663678319863204fa077cbc301df0184077c0ef026113064eb84c089eb092424241438a66050e5f18143828605ea171cbc705c72f5c171c2e309eb01e427ac30b046913ce27984f589ea14ca342c2290d0b14ac342c2370d091b3e1df86cf879204fa171cbd705c701e417146a58452) (ReplayFast.packedGroup 6 0x1ea4026c0d9009b036c026c0d7009b0334026c0d5009b2f04026c0ed009b1234026c305009b14fc026c60b009b113c026c313009b1524026cbe1009b0324026c12d009b01340a4cbd7029301e40a4c1290293094c0a4c25f02930a940a4c3250293162c0a4c9ef04c90136182804d8a9201365e5804d816e01360e1804d8bfe01360c2804d82fa01362aa804c825b15b45e540ed979603b618f807081b72f2c06dc07101b72f1c06dcbb501b72a3406dc0a301b7129406dc81f01b72f0c06dc7a901b7154406dcbd701b7254c06dc0db01db03e4076cbc101db070c076c12d09c1036e5e580db863e01c206ccbcb01b301c406ccbc701b3129406cc81f01b32f0c06cc2590b99028e5e580a380e2028e5e380a3903e028e5e180a380ce028e54680a38f52028e5da80a3863e028e0d280a3814603665e080d984b2036622780d98e72036622f80d9894a036602080d986ce036619b80d98626036606d80d98192036620b80d9979e03660a380d982ae036630c80d881b72f8406dcbcb01b7207c06dcbc101b71ce406dca8d01b72f0c06dc06701b71ea406dc0f901b7190c06dc25301b7036c076c3b9028d036e12c80db951a036e5da80db82aa036e35180db8a621112038c7a900e32ed4038c1af00e301c406dc2d101b72f2c06dcbb501b70e8406dcbc101b71ce406dc0db01db0ebc23340db9782036e5e580db8e72036e03380db951a036e3d480db85d2036e0ab814680e31ea4038cbb500e306bc038c07101b703b45e34071978e01c603880db9796036e1e880db82a6036e06d8149894a052612c814982be11da06dc0db0291057e2df815f8fb2057e56d815f976a057e2e385f282a72f2c0a9cbc302a7194c0a9c07102a712940a9cadb02a709640a9c47702a70c4c0a9c37702a71eec0a9c5c707b105265e38149976a05263d4814980e2052613e814997c2052625286ae81db096421540d981b203b6064818281b30fd406cc14902f901c603880d881b72f1c06dc06701b708ec1ff40d99796036639c8bc080e32f3c038c07101b3036406dcbc701b7129434540d981b2036e1e88bc281b31ea406cca8d01b3051c06cc15701b3019c06ccbb501b30f2c06cc1ab01b30edc06cc3c301b32f5c06cc13f01b32f1c06cc0d901b71c2c06dc5fb04d103660be80d98a82036629e80d9880603660178bc080e301c406ccbc301b3096406ccbc7014712942e640718f5201c65e58071951a01c60a3807182ae01c65da807183ce01c636f807180e2028e0b880a385aa028e0f480a3894e028e56d80a38ca6028e35d80a386ee028e0a980a3812a028e07680a3814603661c680d988b203665e580d986f203665ec80d985322f02051c10b01472f3c051c7a901472a34051c4a701470964051c06701470c6c051cb4f0147187c051c21f01470894051c0e90147028c06ccbd701b3127434740a386b2028e2bd80a3805e2f02038c07101470f445e140718f5201c65e58071976a01c60b8807185aa01c60f48071979e01c603380718ca601c61bb8071849201c61db8071878601c609f8071854a01c60be807186361822033cbdf00cf019c038c07101470f445e140938b3213f2038cbc700e301c4049cbcb0127207c049c1f1178101c65da8071979601c612c807195b601c603880938126028e39980a3814603665f080d9964e036642c80d88147080c357409380e2024e5e5809395b6024e12c8093903e024e3298093951a024e3d48093976a024e25380938242024e04980a386ee028e41380a38146036e5f080d985b60366252837a8147080c357409390720dda038cbcb00e32b74038cadb00e3019c038c3cf00e3207c038c65300e31a44038ca8d00e31ea4038cbb500e32f3c038cc2700e30aac038c1e700e305c4038c6bb00e3024c038c3cb00e31c54038c2d500e32f5c038c3c300e30834038c14700e3129c038c37700e3055c038c0710147028c06cc09501b3092406cc27901b305b406cc15f01b30b6c06cc4a501b31abc06cc5e901b30c4c06cc54701b3036c06cc34b01b3000c06cc45d01b30e1406cc0d9059319ac56540db97ae036e5e780db8636036e06d82c9853e0b2607682c9843e0b2611282c994aa0b2619c82c981d20b2656582c997b20b2626782c9870a0b264a282c986420b265f282c98cce0b262fa847a84f3055c13cc06704f32ed413ccbcb04f3207c13cc7a904f30aac13cc3cb04f32f5c13cc17104f30abc13ccc2704f32b6c13cc69104f32a3413cc1f304f309e4164cb6f0593100c164c0db05932f64164c15f059303b4164cb7f067108365e5820d8e722f020afcbe102bf1294357406797be019e0338bc682a7036c0a9c0d902a70e3422c40678892019e5eb8067895e019e3488067951a019e3d48067976a019e5e5806782a6019e5e180678aa2019e03c806782be019e0b5806782da019e34580678252019e5e08067860a019e246806784be019e12980678a86019e2a380678c16019e2d0806784c6019e5f08067892e019e14c8067841a019e2f68067979e019e14f806780ce1b620a9c2c902a711240a9cbd702a712bc0a9c5bd02a709640a942c997960b2622482c997ae0b2634882c9976a0b265e782c985560b2616483818c1e0e061d083818702116214cc7390531183e224860f97ae183e257860f84b20ca22f9cbe10be7))) (q (ReplayFast.packedGroup 6 0x4661e8811988b204661b881198706046622f811981b604662338119890a04663298119849204661c7811981f2046600f8119860a046608c811b8be2046e10d811b8c3e097a08cc1a502332f2c08cc2f502330c1408cc45f02330b4408cc0f90233007c08ccbcf0233116408cc37102330e0c08ccc27023317c408cc21b02330a7c12f40db8e722f02068c3d10d15026e5e5809b813603465e180d1903e03465e480d183e22f02061c4e30915026e5e5809b84b2026e5e3809b8bae026e2f4809b8d16026e857809b95ba026e56d809b8016026e5e7809ba182026e357809b97c2026e209809b8726026e04d80c38356030e11d85d881370f3c04dcbc901372f2c04dcbc30137207c04dc6530137026c061c267018709d4061c24301870af4061c211018701ec061c1b501870d94061c7fd06ed026e5e5809b9786026e40f809b9792026e06d809b9e56026e0f7809b979e026e26d809b885e026e6bc809b8786026e35b809b81ea026e0df809b9c3e026e037809b8d72026e7bf809b97ae026e1e7809b8ca6026e77a809b9d62026e81a809b809a026e843809b9d96026e068809b8806026e716809b8136030e21080c38186046610c8bc081370de404dcbc9013713c404dc4d30137116c04dc4cf01371ccc04dc24301370ddc04dc0950137026c08cc4a7023311d408cca990233055c08cc3210233199c08ccbc1023317dc0ac40d19e56034672e80d18cde034676080d1877a03461ed80d187c603465e180d1903e03465e480d181b603461e180d18d7203461e780d1a06a034608c80d1895603460f380d190ce03463d380d19c5a034671a80d082333cac08cce5d023319bc08ccec102330ef408cc3db02330f8c08ccbc30233207c08ccbc90233036c08cc70b02331c5408cc705023336bc08cc6c7023338dc068ce5301a30d4c06840db8f46036e432817081a3003c068c3c501a30a3c068c42301a33974068cbc901a32f64068cfad01a32a64068c33f01a30524068c0db01a30724068c42101a341f4068d07b01a3134c068c0c501a310fc068c733041d030e6bc80c39786030e38580c38e2a030e38280c39b5e030e77a80c39cba030e5e780c389b6030e21780c381ea030e0df80c38722030e33780c39d82030e1de80c387b6030e1f180c397ae030e09e80c39c6a030e72980c3838e030e75e80c3873e030e1ea80c38d02030e2b480c39efe030e36380c3838a030e1ad80c39d72030e1cd80c387a6030e33680c39eea030e7c580c39f4e030e00780c3878a030e14780c38846030e00080c39792030e2fe80c38712030e3698e44814b2f04052c739014b1874154400b9796002e5e4800b801602960d280a58b1202965ec80a59532029605280c38cee030e2dc80c397c2030e19b80c39782030e39c80c38c3a030e24280c390721282052c3d10d15002e5e4800b9796002e5e1800b903e002e00580a583e22f02005cbcb00172f0c005cbc700170134005cadd00171a2c005c5e900170f0c005c313001716fc005c1750017002c052cbd9014b100c052c379014b1174052c0a5018708a4061c5b5018715d45f040a58486029611d851880172f2c005c259001700fc005c68b00170f0c005c6ab001710bc005c5e9001716fc005c17500170c4c005c3cf00172f0c005cbc70017175c005cbc9001738b4005d0af00172b74005cd7900173ac4005c5e300173974005c01500173b04005c00f00174304005d03500172a64005c15b00171584005c0f500171b24005c39100173944005c1c700173af4005c3c100170744005c6af00172f84005c41300172c9c005c58b00170e4c005c36900170e34005c003001736bc005c45d001704f4005c385001738d4005ce4d00170d6c005ceb900170eec005c1cf0017002c052cbcb014b17a4052c313014b2f0c052c81f014b16fc052c6af014b0b94052cbe1014b162c052c0a501872c9c061cadd0187194c061cbd70187036c061cf7f018738b4061cadb01872f24061c5e301873974061ceb101870134061d087018707bc061c6c701870a44061c18f01870a4c061c1cd01870474061c4230187030c068c23b01a31764068cef301a30a14068c3d301a33ddc068c11b01a33e3c068cf7301a30004068cf8b01a33e9c068c0d10233058c08cc37702333b2c08cc7bd02331eec08cc19d0233134c08cc11902a7139421040d1836a03463ec80d18876034624380d18ae2034603d80d181960342061cb2701872f24061ca9901872b74061cbc30187207c061c6b5018712ac061c7a301871e9c061c70501872f94061c58f01871844061c4a1018706d4061c7d9018719ec061c8530187030c1b241498966052606d84d8809b01345e4404f8a7e013e01b804f97c2013e4e9854a806f14fc01bc305006f2f8401bc3130c49007616a801d97be00762df801d90b20076182801d806e007600e804f809e1042096cbc3025b1544096c217046102de33080b6808f011c1da40ed81aa03b6207849a81b72f0c06dc4b501b717d41b240d99786036620d80d9883e0366064854c814711945e14071863601c62bc8b7280cf11c4033c0af073101365ef804d9796013602680678e722f02026cbcb009b01c4026c81f009b2f0c026c1a5009b2f2c026c071009b2f1c026cbb5009b2a34026c0a3009b1294026c81f009b2f0c026c067009b) (q (ReplayFast.packedGroup 6 0x1694023c3a9008f070c023c6a5008f011c06cc5ed01b3191406ccb7301b316c406cc4cf01b3132406ccbe101b320e406cc23501b307b406cc5f101b316bc06cc16901b3177406cc4eb01b31c1c038ca0f057500f6026803d805e00f65e3803d894a00f65e0803d979200f65e5803d82a600f6005803d976e00f6014803d8dc200f60f8803d825a00f65eb803d889a070a014c15300530134014cbc700531294014c02f0053002c014cbb700532f2c014c2d500530364014c22f00532f24014c2d10053036c014c1230053045c014c85500532184014cbcf00532f84014c071005300a401ec255007b1a9401ec165007b2f6401ec505007b019401ec4ef007b13b401ec49b007b01d401ec4cf007b16ec01ec199007b08d401ec061007b050c01ecbe3007b309c01ec21d007b121401ec7b9053d00a65e38029894a00a62d28029807a00a6014815f84ba084208bcbcb022f002c08bc153022f036408bc123022f013408bc02f022f2f2408bc0db022f0b5408bcbc7022f2edc08bc159022f2f3c08bc15b022f019408bcbc1022f045c0afc05d02bf13d40afc15502bf1b5c0afc1df02bf07b40afc66502bf133c3014123845e048e2a081238b46191208bc153022f2f2c08bc04d022f002c08bc02f022f2f1c08bc0d9022f2f2408bc0db022f056408bc15b022f2f0408bc065022f2f3c08bc22f022f0b5408bc4a5022f2edc08bc123022f15cc08bc11b022f178408bc44f022f045c0aa412380ca048e5e58123805e048e00581239792048e06d8123978e048e252812387ae048e1e4812397ae048e09e81238386048e1fb8123899e048e0aa8123824608d20adcbcf02b70b540adcbc702b712940adc6a502b716940adc4cd02b7131c0adc59702b70e740adc25d02b713d42b741599796056600581599792056606d8159845e05665db8159978205660ac815b97b2056e1f084c082b308bc0acc4d102b310a45b940d982a6036601780d9979603665e080d99792036606d80d981b205665e78159834a0562036c2d100db2f1c036c1f100d905660058159976e056617a81559796055616881558936055632d846681b3013406ccbc701b3129406cc52101b3002c06cc5bf01b3055406cc0d90ae505561e8802e82a72f1c0a9c02f02a7096436241398272065a0a4c161053d03c6365822881cf03c4073c0e702930fe40a4c54f0c0504f6223813d861a121208dc30d090904665e081198c9604663f58119812211c206ccbb701b3110c06cc61501b316542af40d18d961a1204dc31301371ef404dc5430a2900be005802f978600be38b802f976e00be017809b8bf62f1a017cbdf005f2f24017cbc3005f2f2c017c653005f00bc04dc46701372f2c04dc739178100be5e5802f809a00be005802f978600be329802f8e2e00be101802f84b200be5e3802f978600be017809b8652026e03e809b8876026e22980438a42010e291804380aa102201ccbdf00731294357402f97be00be1cb802f934a00be2bb832880172f7c005cbcb001700e4005cba100172f84005c00b005f2f1c017c4a5066d002e01c800b801600be5b1802f96c200be203802f979200be04d802f808600be0d2802f87a200be2c4802f97ae00be22c802f870a00be0178bc081372f2404dc00b013700e404dcb5d01372f0c04dc1f1178100e60058039880e00e65e58039813600e601c80d1903e034618f80d1978603465e380d1834a03462c480d1894a034636280d1866e034622c80d188be03465ec80d186ce034629880d18b2a03465e080d197c203461c180d186e2034618980d181b203462c580d19792034616580d1870e034654c80d18486046a01cc03901a30f44068c09b01a3002c068cbcb01a3034408cc119027b2f2409ec149027b096409ec2d7027b14c409ec2d10279052601c81498d8a2f1a09ec3af079904660058119807204662d08119978e1b12068c03901a3026c068cbcb01a3194c068c46701a3080c068c3d10d1500e604d8039979600e65e180398ca600e62338039979600e60058039813600e65e180398ca600e60688039848600e608c803985fa00e616b8039880e00e65b380398a3e00e65e380398bf600e6385803985e600e628b803882330ac408cc2af02332f3c08cc46702330d0c08ccb67094d034600580d1809a03465e180d1979603465e480d18406034628080d197b2034604d80d18ca6034616b80d1814a03465eb80d187960ca204dcbcb01372f2404dc7391781002e005809b978e026e2528bde80172f7c005c00b01372e8404dcbe10137026c068c3d10669026e5e4809b8016026e5e5809b9786026e40f809b813603460f88bc081372e8404dcbe10d5d002e04d800b834a002e2c4800b97b2002e1e8800b801603465e580d181a204662dc8119863604665e4811985ea046654c8119849e046622c811988be04661c1811986e2046608c813d903e04f62e6813d978204f639c813d8c3a04f608d813d8486051a08dcbc702370c1408dcbcf02372f2c08dc6d50237047408dc3510237035c08dc0f90237190c08dc2530237007c08dc5f10237046c09ec21b027b309c153411d8c2e04a208dcbcf023703e408dc6430237094c08dc01f0237086c14f41199796046617a8119979e04660d2811985a204663208119863604662c4811997b2046654c8119978e) (ReplayFast.packedGroup 6 0x11e09b80479172011e0bf804788de011e155804780e6011e03886da808b00a4022c00b008b007c022c22f008b0134022cbcb008b00bc022c017008b055c022cbc7008b1294022c5f1008b2f24022c0db008b00f4022c021008b1344022cbb7008b133c022c4c9008b08a4022c235008b0184022cb73008b0c6c022c281008b03c4022c239008b2f3c022c2d9008b087c022c137008b13d414f4021845e00865e48021978e00862528021976e00865ec802184aa00864eb80218b3a00862c6802184120086105802180420116332804580c601161e88572807b2f2c01ec04d007b00bc01ec00b007b00a401ec01f007b2f2401ec0db007b0b4401ec22f007b005c01ec157007b2f1c01ec4a5007b2edc01ec6d5007b2f0401ec047007b1b8401ec03d008b2f84022c04500bf0b8c02fc4d100bf08a402fc4cf00bf132402fc0b700bf149c02fc23500bf2f3c02fc5af00bf176402fc11900bf12ac02fc10100bf1c5c02fc09300bf03e402fc0eb00bf13cc02fc48b00bf0c4c1824045845e01165e3804597b2011612a804593ae01162668045898e01162c6804583da082a01ecbc7007b129401ec543007b017c01ec0a1007b08a401ec4ed007b00f4022405f97b2017e0e1805f84aa017e5eb805f8b3a017e1eb8572808f2f2c023c04d008f002c023c029008f007c023c22f008f005c023c157008f2f24023c0db008f2f1c023c4a5008f17c4023cbb7008f0b54023c159008f2f3c023c15b008f0194023c4f5008f017c023c04700db1344036c4cf00db2dcc036c0e900db0e74036c31b00db087c036c14904b9011e0058047805e011e0148047803e011e5e080479792011e1178047978e011e2528047976e011e5ec80478386011e12a804793ae011e5eb80478b3a011e2c6804787ae011e1fe806c803f00a400fc017003f055c00fc04d003f2f1c00fc4a5003f00bc00fc00b003f2edc00fcbcb003f011c00fc243003f0bf400fc215003f08ec00fc237003f08fc00fcbc9003f05c400fc62f003f0b4400fc551003f2f5c00fc01f01332f8404cc8610133216404cc11701332f3c04cc0ef0133302c04cc09d013314dc04ccbc101332a6404cc739013302dc04cc475013313d404cc3d10133049c04cc0f9013316bc04cc1ff013303ac04cc0f30133037404cc119013309c404cc685013313cc04cc36d013300c404cc10101330c4c04cc35d01330d2c04cc8bd01332d5404ccb25013311bc04cc6bf01330bac04cc099013711f404dc8d1084d007e5e3801f805e007e014801f9796007e026801f808e007e5e4801f85a2007e005801f976e007e17e801f8486007e11d801f8c5e007e2a8801f97ae007e0b8801f802e007e252801f81a2007e06c801f9816007e5e0801f8e72007e1e8801f8136007e1c7801f8236007e286801f8d96007e00f846282370de429540d98aa203665eb80d9801603660e18bc081a31294068c0ef01a3150c068c0d901a303ac068c0d1022f2f2408bcbd9022f275c08bca99022f0f4408bc58d024d0366303829c813700bc04dc00b01372f2c04dc133013703e404dc5af0137194c04dc7170137269404dc6a701371fc43f54047809a011e5e48047978e011e25280478016011e5e08047889a011e5e380478386011e2548bd6808b2f1c022c4a5008b1b54022c4dd008b150c022c047008b15cc022c2dd008b01142f0409387a200ba01ec3d7007b2f5c01ec3c9007b2f1c01ec4a5007b1b5401ecbcb007b036c01ecbc1007b070c01ec4e90079011e5e38047894a011e36a80479796011e06d804789ba011e2a180478ae6011e08d80478bc2011e075804580f2011636583ee807b027401ecbcb007b13bc01ec6cb007b150c01ec0dd007b066401ec139027900a612c8029978e00a601786c4802f2f1c00bc00b002f2edc00bc029002f090c00bc2fd002f085400bc23b002f17ec00bcbc9002f05c400bc711002f005c01ec22f007b141c01ec03d008b0b44022c123008b126c022c2e9008b2f3c022c093008b16fc0fc403d978e00f6017803d84b21b1200bc00b002f2edc00bcbc7002f00a400bc5fb002f1c4400bc23b002f090c00bc171002f2f2400bc2fd002f00f400bc2d1002f005c022c855008b2f3c022c2f50935005e5e380178052005e11d80178016005e12180178c5e005e5db801785fa005e01780179792005e01e801785a2005e2a8801797ae005e2fd80178e22005e10a8017802e01165e780458936011607380458262011607c804583fe01161df804597820116139804583860116123854e802f2f1c00bcbcb002f00a400bc23b002f002c00bc243002f18bc00bcbb7002f0bf400bc02f002f2f2400bc03d002f0b4400bc551002f2f5c00bc5fb002f1c4400bc171002f08fc00bc237002f085400bc4a5002f16fc00bc859002f011400bcbc1002f1ce400bc1c3002f0b2c00bc13d002f0f2400bc40f002f15cc00bc0f9002f005c0c0403d978e00f6017803d84b21b12014cbcb00530134014c02f0053002c014c153005300f4014cbc90053036c014c2d10053048c014cbb7005300a4023c6e1008f2f04023c155008f2f3c023c22f008f2f24023c0db008f2f04023c3f1008f048c023cbc7008f1294023cbb7008f1214023c467008f0e9c023c1f1008f196c023c661008f04b4023c2e9008f026c023cbd7008f))))) (q (q (q (ReplayFast.packedGroup 6 0x2f04002c739000b1234002c029000b00bc002c243000b08ec002c03d000b08fc002c237000b2f0c002c005003f035400fc0ed003f00ec00fc38f003f03e400fc01f008f0274023c0eb008f08bc023c0dd008f1a14023c0310629001602680059796001600b8005978e001601180058476001640f8005978600160058005804200160148005805e001612180059792001601e8005976e001612a800597b20016022800597be00162528005860a00162a48005809e00165e080058e72001611f8005846e001609f8005808e0016322800596e20016117800586360016002804b81ae012e064804b8766012e1bc804b8096017e20a805f8092017e5eb805f86ae017e03c805f813a017e06e812880972f64025cbc300970ecc025c37900971054025c04900970d5c025c5d300970274025c0dd0bd500162528005978600161c7800581f200162a68005893600160758005829e00163428005800a14ca023c04d008f2f2c023c017008f2f1c023c023008f08ec023c81f008f002c023c021008f00a4023c02f008f090c023cbc9008f00f4023cbdf008f1294023c045008f2f04023c739008f0c14023c549008f2edc023c047009708dc025c05f00972f2c025c00b00970084025c029009700bc025c0230097090c025c01700972f1c025c23b00972f24025c03d0097207c025cbdf00970114025cbc100971ce4025c8130097035c025c62300971294025c30500971524025cbc300970324025c0cd009704fc025cbb700970954025cbd90097013c025c54700972854025c3b300970de4025c4910097012c030c04900c30b54030c29f00c3112c030c16b00c303dc030c35700c308bc030c4c900c31b64253405f9786017e5e4805f84aa017e5ec805f809e017e5e5805f9782017e39c805f894a017e1c7805f81f2017e24d805f803e017e075805f845e017e299805f8d0a017e01983b2808b2f2c022c31f002d00f65db803d979e00f6593803d90b200f62a5803d8bda00f6248803d950200f6549803d940600f606784c280470084011cbdf00470134011cbc70047002c011cbb700472f24011c25500472f64011c023007b059401ec22f0b21008e5e580238016008e5db8023802e008e40f80238042008e5e4802384aa008e5ec8023808a008e5ef8023978e008e2528023860a008e2a48023809e008e01e8022809f2f0c027c0e7009f153c027c0cd01f100f65e5803d802e00f65e3803d903e00f65e1803d809a00f6409803d808a00f608e803d80f200f67bf803d807a013e5ef804f8bb2013e795804f9c5a013e0f7804f82ce013e6bd804f8ac6013e0d4804f89b6013e07a804f837e013e70f804f9c6a013e729804f8336013e72e804f838e013e761804f8382013e765804f877a013e0e8804f851e013e6d7804f8d8e013e0e2804f86b6013e75f804f873e013e0e7804f87c6013e211804f894a013e182804f8a8e013e5e0804f891a013e010804f8016013e352804f976e013e5e4804f84aa013e5ec804f85c6013e03a804f9f5e013e2ef804f8daa013e860804fa15e013e017804f8826013e1c9804f8052013e292804fa10e013e06a804f81da013e29a804f81f2013e04e804f9d62013e023804f8a8a013e075804f84c6013e75c804f9dea013e148804f880a013e279804f8422013e1cd804f87aa013e0c7804f804e013e83e804f8aa6013e340804f833a013e0c6804f8842013e336804f8ad2013e14a804f821e013e08a804f9eea013e000804f8166013e7c6804f872a013e7d1804f9f4e013e1b7804f83ae013e0ee813480472f2c011c01700472f1c011c81f00472f0c011c04d0047204c011c04500470474011c03d00472f7c011c4a500470c14011c54700471524011cbc100471234011c0210047002c011c6a500472edc011cbc900470954011cbd9004701d4011c5df00471b54011c13f0047011c011c04f0047035c011c0c90047044c011c62300472f1c011c4a50047116c011c3b300470504011c41500471064011c04900470e74011c1ed004703a4011c2730047008c02fc02700bf0b3c02fc533012d013e2a4804f827e013e5e3804f9786013e03a804f894a013e36a804f81f2013e24d804f8c86013e075804f84a6013e131804f813a013e108804f80b2013e202804f8046013e2af829e808f2edc023c325009d01165e58045863e005a01ec02f007b00a401ec021007b2f2c01ec00b007b2edc01ecbcf007b2c9c01ec859007b152c01ecb73007b274c01ecbc9007b06c401eca81007b2a4c01ec4c3007b123c067402f979600be00b802f97be00be5e3802f894a0cda014cbcb0053005c014cbc700532f7c014cbe10053129419b4021802e00865e58021903e00865e1802197be00865e38021894a008612c85cc803f1ab45b5401797be005e5e58017802e007e00f8021845e00865e480218a6e00860178021805200865e58021809a00860058021803e00865e4802185a200860918021845e008600b802182ae00865e38021894a00865db80218be2008606d8021828e008601e802180420116171804589a201161148045899e01162648045854601165e0804582ca01165b58045846a011605b8045939201162d7804580c2011608c80458c0201161758045808a011e5f0804790c2011e3708047864e011e367804789e6011e271804781fa) (ReplayFast.packedGroup 6 0x1404069c52901a72f64069c4e301a7278c069ca9116e900b6049802d8b3e00b6002802d978a00b6388802d97be00b65e5802d903e00b65e1802d87a200b60d3802d978200b601680d3886a2f62067c287019f1ae45f0402b80ca00ae067802a81a32f7c068c49501a3151c1b340939796024e5e38093903e024e3628bc2811b2f7c046c559011b17440744065979601965ef8065978e0196252806480772f3c01dc08d007706dc01d406580ca024e40f80939786024e0688bde80cb207c032c89700cb2204032c89300cb2264032c0d500c900ee0ae803a80cb1234032cbdf00cb0c14032c53f00cb2f84032c065012714c4049c31301272f0c049c00501272f14049c09301a7034c06cc9e301b3278406ccb5701b32f6406cc24501b306cc06cc0030459024e00280939792024e2b58bc080cb0964032cbc700cb2f0c032c23b00cb0194049c4e7012501960028065978a01964f180658a26019206ac81f01ab2f0c06ac3d117bd034e00284a281a3225c068c3d101a30bec068c00501a32f14068cbc101a3025c31e40cf9752033e19b8be0819b20dc25040c9817603262528bde81770dac5ef40b988c202e6611845c810f021c05cc08f090101862058061823e01868438061897a16ca02fc05f00c102de5e280b7978602de5e080b78c9a02de23980b781720c72056c6d1015b0c44056c46d015b02b405b40b9862202e623680b9815e02de05c8088816b0fac05ac395016b0afc05ac36f016b40d405ac191016b149414540a1894a173204ecb77204d026e5e2809b93c2026e3288472813311345ec40978a82025e4ed809793c6025e21a8bd8812706cc1844085817a19fa03ac3790a5901ce4f083a480e31a240f6406d845e01b6121806d884a1132032c9db00cb1504032c3d100cb1594032c34507bd018e30c80638c9a0c72030c5d503ed017e3b2858480af3de4350405597a20156381805590ce1242027cbc1009f1cd4191404d800a2f42025c4b90097040422f4047816a011e05d846a808b209c022c83906bd00f65ef803d877e0f9a01dc7bd08fd00be252836a80571ea42484029978e00a61048029853600a602a81ec8047096423340218056079a00ec37306a9005e6bc80179786005e2178017829a005e0d480178caa041a002cbcb000b005c002c81f000b2f0c002c1a50009002e267800b8992002e13580e8800b00a4002c021000b2f2c002c017000b2f7c002c04d000b2f1c002c4a5000b207c002cbc3000b002c002cbb7000b001400ec023003b0c1400ec48d003b2f0400ec549003b14c400ec5a1003b167400ec52f003b165400ec02f003b007401dc3af007700ec01ec243007b08ec01ec4df007b2f2401ec2d5007b216401ec7390c6d00ee5e5803b809a00ee00b803b903e00ee5ef803b800a00ee011803b978e00ee5e0803b894a00ee00e803b805a00ee2808bd8805b0ebc016c61b007500765e5801d802e00765ef801d90260076026801d978e0076252801d800a0076011801d860a00762a4801d903e00765e1801d80160076010801d805200765e0801d891a00762ce801d8a5e0076017801d863200762cf801d8b2a00762d0801d8a6200762a3801d803a00b606b802d82f600b60ab802d979200b639c802d88d200b6311802d805a00f6121803d88ea00f641d803d854200de2ea86d8805b2f2c016c04d005b002c016c017005b207c016cbc3005b204c016c021005b00a4016cbdf005b0014016c023005b2f1c016cbc1005b1294016c48d005b1674016c52f005b00bc016c531005b1684016c59f005b0074016c0d7005b0c14016c549005b0c64016c17b005b055c016c03b005b2f64016cbc9005b1ce4016c623005b0274016c075005b1654016c6d5005b00dc016c02d054900ee01d803d848600f6165803d8e722f2201dcbc700772f0c01dc11d00770d4401dc0db179100be5ef802f978e00be252802f860a00be189802f866a00be5db802f979e00be593802f90b200be2c5802f85ca00be017803b97b200ee01b803b848600ee11d803b892200ee5e4803b940600ee504803b940e00ee351803b950200ee549803b898600ee271803b81a600ee065803b86ea11e201bcbdf006f2f1c01bc4a5006f0c1401bc313006f0cd401bc2e5006f2edc01bc229006f08ac01bc2e3006f2acc01bc3ab006f02dc01bc325006d00be2608bc8803b2f7c00ec305003b152400ecbc3003b154400ec4fb003b05fc00ec111003b2f5c00ecbcf003b0074017c0b704f5008e5e58023863e005a00fc0850ce100160148005804200165e58005802e00165ef8005978e00162528005903e00165e18005801600165db8005805e001601180058486001611d8005846e001611f80059792001612a800597b2001601e8005808a00161828005891a00165e080058a9200162a380058e7200160278005800a007e388801f93b6007e1d7801f82ca007e26f801f8c32007e2a5801f96e2007e311801f845e007e16a801f8dea007e23a801f8636007e0a5801f85ee007e14f801f82e6007e0b7801f843e007e111801f8baa007e07c801f81ba007e074801f86da007e02b8320800b2f2c002c00b000b2edc002c017000b207c002c021000b0134002cbc7000b008c002cbc9000b0954002cbd9000b0114002cbdf000b1294002c305000b1524002c04f000b)) (q (ReplayFast.packedGroup 6 0x1401ecbc5007b2f0c01ec64f007b015401ec005007b00f4032c63900cb0de45ec4055800a01565e280559786015601e8055978e01563d48055848601565ef805580520156252805597960156327805580aa019603e804280ab2f7c02acbc300ab2f1c02ac4a500ab00a402ac3cf00ab2f0402ac68b03e1014613b805180a205e2021c043041100f601e805597860156002833a809b0e14026c379009b0df4119403d913a00f6026803d978a00f6447803d978e00f65ef803d894a00f62e6803d84b200f65e5803d81b600f61d78466805b0e2c5e4402b93b6139a014cbdf00532f2c014c81f00532f0c014cbc7005300a4015c3d100f100a65e58029978e00a640f8029978600a6014802b84b2012a014cbdf00532f2c014cbc700530284014c4a500532f24014c02b0053207c014cbc300530014014cbc500530a5c014cbd9005300b4014c243005321f4014c657005301b4014cb6b00530594014c54100532744014c33700530d9c014c22900530b8c014c3d100530de4014c44d00530504014c45b00532f84014c31300531184014c029007b2f0401ec07b007b18ec01ec619007b176c01ec361007b019c01ec8b9007b27ec061402d81a200b6117802d800a00b65e2802d979200b6015802d852e00b65ec802d97be00b65e5802d978e00b6050802d894a00b640f802d978600b6409802d80ca00b61e8802d812600b61bc802d860a00b601e802d97c200b6295802d80aa00b65e0802d8cb600b639c802d8c3200b62f3802d862600b65f0802d979200b6549802d978a00b614b802d97b200b65e1802d979600b65e0802d8cb600b630c802d8bb600b623a802d812a00b6169802d808a00b65e7802d8c4600b605c802d8a8200b61fd802d96e200b6240802d810e00b60a8802d964a00b603b802c81732f1405cc6190173196c05ccbe101730de405cc3d1017310d405cc0b901a7069c069c56b01a70c74069c9e101a72d4c069c08f097d034600280d1978a03465e580d18ada2f02050cbc901432f2c050c00501432f14050c7a901432a34050c56d1781024e19b8bca81233ddc048cf6f01233e3c1f44079974201e65f0806b97be01ae252853e80bf3e3402fcf8b00bf18b47b7404b81422f7a015cbdf0057024c015c531005714bc015cbcb00572f1c015c81f00572f0c015c00500572f14015c3d1005700ac025c0d300970374025c33700970d9c025c03d0097012c02fc24300bf223c02fc87d00bf017c035c07900d70a6c035c1df00d70944035c26300d707b4035c12b00d715f4035c0d700d72f24035c4c700d71ea4035c50100d714a4035c06b01232f64048c12501230b84048c35f01230544048c847053d01e65e58079978601e65e380798cae01e65e580798c7601e61218079857201e65ec807989a201e622680798f522f2202fc24300bf2f1c02fc25b00bf084402fc29b00bf06d402fc63b00bf0ae402fcbd900bf134402fc44d00bf1ea45e4404b9782012e075804b9796012e002804b978a012e32d804b80ca012e5e3804b903e012e5e1804b97be012e06e804b86ce012e069804b87a2012e025805f85aa017e12f805f8922017e0d3805f8e22017e094805f8572017e21b8bd880972f7c025c093009714bc025cbcb0097204c025c81f00972f0c025cbc700970344025c02b00972f24025cbc1009703ac025c00500972f14025c619009711d4025c0370097196c025c259009711a4025c83b0097039c025c0dd009700f4025c3d1009714c4025c04b00bf09cc02fc3f300bf111c02fc05f00f315fc14f405f81b22f12025cbcb00970014025cbc500972f04025c65b0097024c025c259009703ac025c469009700ac025cbc900971864025c475009720ec025c0e70097207c025cbc300972f7c025c0dd009700f4025cbc700970d9c025c3d1009714c4025c52f0097098c025c1ed0097012c02fc57d00bf175402fc12900bf0a7c02fc1a700bf054418e404b9796012e5e0804b81d6012e5e3804b97be012e049804b8a5e012e0f6804b8996012e015804b8afa012e40f804b9786012e06e804b86ce012e12d804b800a012e5e2804b8cb6012e12c804b88d2012e073804b8626012e19b804b97c2012e01e804b81a6012e1e8804b8a62012e03d804b80f2012e0ff804b8572012e5eb804b97b2012e200804b889a012e5e4804b8c32012e003804b88ea012e238804b86c2012e41d804b812a012e02f804b8122012e45b804b853e012e16d804b82a2012e18e804b834e012e43f804b8096122a06cc15101b3006c06cc0d9063903ae5e580eb8e722f22073c09301cf00ac073c25901cf0014073cbc501cf0924073cbc101cf176c5e440dd978e03762528bde81b3069c18b40d5955e0cf2069cbdf01a72f1c069c4a501a72f2c069c33701a72e845f0402d8d8200b6258818880572f2c015c81f00572f0c015cbdf00570f44015cbc7005700ac016cba1005b2f84016c4a5066900ae5e3802b97be00ae252802b81a600ae016802b979e00ae5e5802b903e00ae5e1802b97be00ae1b3802b8b7e00ae0158bc881a700b4069c09301a71674069cbcf01a72f7c069c52f01a70964069cbcb01a72f1c069c81f01a72f0c069c00501a72f14069c06501a71294069c33701a70d9c069cbe101a70c4c069c5bf01a72c9c069c2e501a71244069c24301a7) (q (ReplayFast.packedGroup 6 0x2d401ac421006b01b401ac09d20f900365e0800d8a820036020800d97be00361e1800d8d56003622e800d806600360f6800d9af20036779800d9d6200365e7800d8bc6003600a800d9d8200360f7800d82ce0036728800d838e003675e800d878200361ed800d87c60036765800d873e00361ea800d8d02003602b800d9efe00365eb800da06a0036857800da1820036209800d872600365f0800d97960036329800d89aa003600f800d8d6e0036049800d9c3e003671a800d84de0036336800d80be00367d3800d87da00360068035862600d62ad8035891200d6046803585a600d655d8035804e00d633e8035831a00d637480358c2600d66d78035832a00d607f8035822a03aa006c477001b09b4006c187001b03ec006c00d006b14ec01ac10d006b051401ac105006b00d421641139796044e002811397a2044e00181139792044e5ef81138232044e5f081138222044e15881138b86044e28d8113973e044e6158113815a044e5b681138a82044e1d8811397ae0282065cbcb01972f2406d4055800601565e4805597960156329805480f339740e34003800601e6002807997a201e60d5807985fe01e611d8bc6803f0f0c3314003800a000e5e8800384b2000e08d800385de000e001801f836a189a001c00500073cb4001cbd100070aac001cef300072f2c001cbdf0007044c001c3c70007191c001c3d100072f0c001c3cb00072f5c001c11b00070984001cecb00073ac4001ce5d00072f3c001cbc90007178c001cadd00070f0c001c6b7000735e4001c0930007096c001ce15000701bc001ce510007071c001cebd00070e7c001c3d500071a04001ce1f00070bbc001c2c70007033c001cf7f000742bc001c2b100074304001c3630007171c001c41300070e4c001cbe100070964001c65900072b6c001c07900072b0c001c00500072f44001c2ab00072f3c001cbe100072c9c001cbc9000730ac001cbcb00072f7c001cadb00072b74001cbc700070a6c001c07b00070284001c01f00072f64001c51500070de40014079800a01e6796807997a201e615580799de601e67588079801e01e672e8079979e01e65e480798bc601e600a80799d8201e61ee8079851e01e61de807987b601e61f18079884601e60888079897601e60908079819601e62f2807994aa01e6269807985ce01e67b980799c5a01e68438079884201e65cf80799f1601e671a8079a06a01e61378078823719745e34113800a044e089811b8cba2f1a089c25902272f2c089c00502272f44089cbdf02272b74089cadb0227047c089c123022711dc089c31302270f44089cbc302270f2c089cbd702270f0c089cbc9022730ac089c11b02270b1c089c2c502270bbc089c44102272f84089c113024b2e7c092cb9d024b2f84092cbcb024b2f04092c0a1024b12dc092cbd9000707f4001c52300071264001c003024b138c2444123894a2f1a089c11f02272f2c089cbdf02270f44089c00502272f44089c44102270ac4089c11102272dbc089c11302470e34091c2c502472f84091cbc302470f0c091cc2b0247046c091cadd02470964091c47702470c4c091c2890247000c091c45d024712dc5e04113800a044e5e8811397be044e12c8113940a044e08981238512048e1898476823f096408fc42b178d046e1e7811b84b2046e2158bc682332f4408cc2c50b85045e334860c822712945e3411197920446002811183622f42087c005021f2f44087cbc9021f0ac4087cbc7021f06c4087c51b0cb9041e002810797a2041e18185c282030014080cbd10203068c080cb9f0b110176264805d8a060176074805d80ba11da04bc1b3012f0f4404b406380c62f1207ec14101fb116c07ec4a5073903ce07980fd844e0c42075c0b301d503e612180f9807a0c0207bc653179503660da80d98146036618880d981b22f5a032c13b00cb1b1c032c29100cb063c032c19d00c903be077830881b301ec06c40bb978e02ee03d80ba81e7069c079c1b308d903c63df845681df08ec5e340ed979603b6329846681d73e8c03640e785962f0206ec65302c5017e7ba805e81b306b45e3403b8c9200ea069cbcb0379034659380d189a203461178b6e81872f3c061c249031102a65e080a997ae02a645e8176807702a401d40bb84262f1a027c04f179102e619a8bde816f02a412640ad800a1712052c6cd0159028632980a4812706a43644087836a119a03ec1a900fb0a3403ece1f00fb38d403ece4d00fb071403ece4300fb1b1c03ec27f00fb364c07a40798cda0242036c39500db075c036c1d50b95019e5ef806780ce01b612c805480cf0084033c4a50b9900865e1802180520086010806784b2019e0f88bc0804301b4010cbcb00432f7c010c4a50043019c010cbc300430014010cbc500431c2c010c029004300f4010c0790043008403ecbe1017501e65ef8079885601e611d8079879e01e603e843a80db019c036cbc300db00a4036c1b500db2f2c036c1a100db0014036cbc500db1c2c036cbc100db1864036c0b700db17dc036c58117ad019e5e18067800a019e5e280678c9e2f2a032c29500cb04bc032c5671de900f65e5803d805200f601e8064802300441ab4065800a01965e280658cb62f0202acbcb00ab036c233403d807a01565e3805580960156319805581b62f2a01ecbcb007b) (ReplayFast.packedGroup 6 0x3af4018c39f00630f54018c6810063015c018c07d00630d6c018ceb900630e6c018c3d3006319b4018c05f00633e9c018c3ed0063003c018c3c500630a3c018cf7900630f94018cbcb0063194c018c1b90063067c018c541006340d4018cbd900634304018c11700631a34018c0ed006311a4018c6230063022c018c30d006309cc018c13b00630394018c54300630794018c1eb0063077c018c241006302f4018cbe10063104c018c55d00633d9c018c37900630e4c018cfa100631294018c00b00633dbc018c3eb006301d4018c41d006340ec018c061006340e4018c1d300630dbc018cf9d00633e1c018cf8100633dfc018c5d300631604018c03101e701a4079c5e101e70cb4079c333002503b65e580ed8e722f02043c149010f2f1c043c1b1010f050c043c1b3010f2f0c043cb6b010f03bc043c0fb010f2f2c043c653010f069c043c483010f021c076c0f301db01ec21d407380d601ce5e78073829201ce0d8807396d601ce5e38073979601ce0a1807397be01ce0148073840a01ce0d38073836601ce5e1807380e603b632980ed902a03b606c80ec80d70524035c1b100d7149c035cbe100d72f1c035cb7300d70c6c035c14300d72f7c035c2f100d700a4035c33100d710f403540a3902a028a0a4c02917a1050e09e814384762f1a04bc3bb012f3aec04bc1ef012d04fe2b08682827b00a45e8401ba0fa006e83d801b96f2006e559801a81d703ac09ec12d027b32845b6410f81de161a082c10f020b0004082c0fb0209028e32980a282770a1c09dc4d517c104e6843813983c204e626981398b821422049c1c501250046008829e80532f24014cbc700530084014c029027309643624029979600a60148139979204e65e081398e7204e60658466826f10cc3b84097826a197a032c24b016100d608c8bca803b00d400ec0650039018e04b801c80030004031407380e60072026c04d003901f601a807c8137000404d403b80760072052c0a5003904d601a86c6826700d41464131806a0652097c5ef003904b614b801c825719cc00e4129800218e2093c5a7003902de05b801c824b18fc00e40b1800202c2091c2b9003904862ed801c823f160c00e411d8b5a007208dc567003904662b6801c822b159400e4113800215aa088c0010a21043e00084f8821b10e400e410787460072082c15d00390406000848081ff188400e40fb93c20072077c9d1003903ae4f1801c81cf276c00e40e38c320072070c70900390376386801c81af1c2c00e40d398de0072065c65b0039031600082b281731aa400e40b58d620072059c001063902be0008472813308bc04cca99013100ae00e802b8b9e00aa054c0a906b902b6000856a813b007404ecbc9013b2a3c04ec621028d024e1ad80938326024e72f80938bc60a42033c067179502362fc8bc080cf00a4033c65300cf2f1c033c067179101b600e83ae80ab06cc0774035800236b200ec0011789006e06284c2803314bc00cc2590033194c00ccbc7003307b400ccbc9003305a400cc73908d1005e200801c800b03745e54003973a1312000c00300030004002c10f003100060008005978600165ef800587a20016002801788562f1a002c017000b2f1c002c00500372f4400dc2b10037000400dcbc30037068c0fd40178036005e002801797a2005e00080179786005e0d180179792005e00180178222005e5b6801797be005e1e8801781a6005e00b803597c200d6080803597b200d65e3803581ce00d611d8035894a00d607c8035978200d618280358c3a00d63218035823a00d606b8350802f005c01ac005006b2f4401ac001006b2f0c01ac1a3006b150401acbdf006b0f4401ac459006b046401ac51d0171006e002801b97a2006e650801b97c2006e1628106802f001400bcbd1002f005c00dcb9f00372f8400dc2f9023100660008019800a0dfa00bc005002f000400bc003002f043c1bf4001800a00065e880018002005e00b801983560bfa00bc005002f2f4400bc23b178d0006002800197a200065e3800184760002006c653001b1ecc2d54001978e0006002800197a20006155800183de00065e48001979e00062f180019de600061588001a18200067588001985600065ef8001a15e000671680019796000632980019cba000600180018222000679680018b86000608c8001815a000616380018586000628d800197c20006209800196da00065ce8001973e00061c980018a8200068438001a06a00061d88001894a00067bf80018082000602a8001902a0006765800181960006234800181e200063dd80018f7a0006089800197b200067d78001820200062bd800186f200060a0800188b6000607e8001845200066bc8001802e00061e180018086000622e800183da0006355800180f600060068001815e00064f080019b5e000614680019c3e000671a800184de000633680018002006623b801984da00660c380198036006629d801983e60066071801980320382000c01500033b04000c1ef0003059c000ce510003071c000cebd00030f04000c3db00030f8c000c39f00030f54000c6810003015c000c05f00033e9c000c3ed0003003c000c3dd00030a3c000c4230003000401acbdf006b156c01ac25f006b023401acd5f006b009c01ac18d006b03fc01ac115006b02cc01acfa3006b)))) (q (q (ReplayFast.packedGroup 6 0x1f60568bc080f300a45e8406f951a01be5ce8b7480c304f4030c23b178d016e071805a80bf00a402fc2b700bf0ab4183405b816a040200dc1a70037035c17f401587860c3a007c1b116d900365e4800d81ba00360d3800d81f2003602d800d84860036070800d80520036198800d888200365f0800d801a003e252800f801e005604c801597b200565b6801584b200562c08015979600565eb80a0801f1294007d087001f104c007cbe1001f1104007c1ef001f40d4007d0c1001f00a4007cf2d001f3974007cbc9001f16a4007c22f001f0344007cb6d001f42bc007c259001f0e4c007c581001f0ca4007c477001f2f2c007c5cd001f0f0c007c25f001f0984007cadd001f2b6c007cd79001f38b4007c06b001f033c007cd5f001f3b2c007ceb1001f006c007c1b5001f2f04007c421001f038c007c131001f1d54250400d98f600365ce8b6e800b2f24002c1a7000b194c002c129000b2f64002c00d000b0014007c1b5001f1f74007c06b001f2b1c01b4005979200160d38005800a003e0828bc0800b00a4002cf2d000b3ac4002ce5d000b2f24002c5e3000b0054002cec1000b069c002c005001f3b2c007c3bd001f046c007c42f001f04cc007c1ef001f01bc007ce51001f071c007cebd001f0e7c007c1cf001f0f8c007ce1f001f38b4007ce35001f3934007c35b001f3ae4007c39b001f0734007c681001f015c007c1b1001f194c007c129001f3ebc007cd79001f0b7c007c0f5001f04d4007c291001f072c007c18f001f19b4007c19d001f017c007cfa7001f0fb4007c07d001f01e4007c00f00c311a4030cbc100c30004030c0e30199003e053800f8156003e09d800f8212003e014800f9e5a003e758800f9cba003e5e4800f8bc6003e00a800f9d82003e00780619d9601861de806183a201861478061823601862178061826601860f7806180de01867288061838e018675e8061873e01860e7806187c6018601a80618ca601860d38061825201867d7806197b201860dc8061833e018612c80618b0201865eb80619efe01864ca80618b92018623580619ede018633c80619f0e01867d1806187d6018620e806180c201fe2e3807f893e0a0a030c58100c33dfc030cf6f00c33e1c030cfa300c30fac030d0af00c34304030c02900c33cb4030cbe100c3104c030cb2700c30e4c030c07f00c340d4030d03b00c30244030c061010340e4040c42b0103074c040c3c301030dbc040cf9d01030e54040cf9901033e5c040c347010306ec040c34d01030d04040c0df01030a54040c32d01033bcc040c2b70d6501fe5cf812e80f3194c03cc1a700f3011c03cc12900f32f6403cc24300f3050403cc07900ff096403fc58100ff2f5c03fc99500ff11ac03fc0bf00ff00e403fcbe100ff2e7403fcb2700ff2b041a5407d8ca601f65e4807d834e01f60d8807d810601f603e807f816601fe250807f817201fe417807f908601fe41b807f88d201fe12c807f95b601fe2c0807f805a01fe5eb807f8bea01fe2c7807f807218a203ec0e3178101e65638036801b069c006cbc9001b003403cc0e3178100365e4800d8ca60036057800d81660036052800d836200360068079819a0dda006c243001b06d40464005848600163298005800a003640a800d801a01e63c1807981b201e633a80b080e72e7401b406b978e01ae11d80fc80cf0304059405b8486016e01e820480b3287c02cca13015d015663d84a08017002c5e4403780162f2201ac3e5006b108c01ac62d1eed00c6162805480272f44009c1b30661002e0a4800b8286002e0d8800b8a36002e005801380520c02005cbdf00170524005c073001706c4005c51b0017050c005c12500172f2c005c06b00172dac005cb73001704b4005c0310017002c009c7391781002e5e7800b8366002e5e5800b9786002e329800b8a82002e234800b8c46002a008cbc3002317dc008c001002311ac008c08f065d002e5e7800b8366002e5e1800b8ca6002e0d3800b978e002e18d800b8362002e252800b8016004600880138a8e004e2a1801384c6004e5f08013859a004e10880139646004e5e0801380f6004e0718013806a004e000801388d6004e2508013811e004e1e78013813e004e03b8013812a004e21580138186004e02c80138f9a004e01b813680232f1c008c4a500232f0c008c50f00230c14008cbd700230f3c008c46b002317dc5e0400b978e002e252800b97b2002e1bc800b8366002e5e1800b8ca6002e0dc800b833e002e0d3800b979e002e186800b89ae002e139800b8a86002e0ef800b97c2002e0058011889a004603a8011955e004602d8011865a0046009801186920046110801080b72f0c02dc03300b7118402dc3cf00b70f2c02dcbc100b710342354013978e004e0ef801381d2004e0f2801397b2004e196801389ee004e009805b89fe016e185805b80b6019e0408067817601fa018d0af0063021c018c12d00633ebc018c14900630494018c1b300632f0c018c06700633cb4018c06b00633bd4018c07300633b2c018ceb1006338b4018cbc7006307bc018c16700632f3c018c1b10063146c018c14300630c1c018ce5d006319bc018cec100630ef4018c3db00630f8c018cb6b006303bc018c0fb006304fc018cd79006306a4018c1330063387c018ce350063394c018c0790063) (q (ReplayFast.packedGroup 6 0x161b3800587a200160d9800580da0016180800584b600161668005824600165ec8005886e00161bc80058c0a001608a800580422db2001cbc7000700a4001cbd100072f24001c23b00070094001cbc300070014001cbcf00070814001c1a700072f2c001c653000701e4001c003001b00a4006cbd1001b003400cc03700332f1c00cc42b003308ec00cc00500332f3c00cc2050033114400cc1a70033175c00ccbd700330f0c00cc02500332f0c00ccbc9003306c400cc3cf0033194c00ccbc10033038c00cc5f70033046400cc1210033019c00cc09b003311ac00ccac7003303c400cc2b70033126400cc1410c550036014800d97a200365e3800d84760036002800d979e017a002c00d000b2f1c002c029000b2f44002c5d7000b2f5c002c025000b2f0c002c003000b1294002c477000b0c4c002c42b000b2f24002c23b000b001400cc019003b03dc00ecbe1003b2c9c00ec01d004f01bc013cb9d004f041c013c0fb004f03bc013cbd9004f1344013c061004f0de4013c52d004f069c013caaf004f0d2c013cbc1004f038c013c5f7004f011c088401d805200765e8801d978e00765e4801d800a0076012801d978600762eb801d97ae0076252801d84760076280801d97b200765e580a0800b2f1c002c029000b2f44002ce5d000b38b4002c4a5000b00fc002c42b000b0f0c002c11f000b10bc002c133000b0e44002c66f000b2f24002c5e3000b3944002c1c7000b3b0c002c00d000b40d4002c1c1000b175c002cbd7000b0094002cd79000b2f0c002c1b1000b000c002d0af000b08ec002cf2d000b4304002c10f000b00b4002cbe1000b2c9c002c0eb000b01cc002c00f000b2f64002c541000b03ec002c229000b0de4002c5a9000b0504002c45b000b04fc002c0cf000b0174002c1e3000b03d4002c103000b387c002c135000b38d4002c093000b0a44002cebf000b063c002c3c1000b025c002cebb000b0744002c1cf000b0a3c002c3e3000b00d4002c02f000b3b2c002c06b000b0e6c002c1b5000b009c002cbcb000b3ac4002cbc1000b072c002c1cd000b0634002c653000b038c002c119000b19b4002c681000b0074002c67d000b001401dc05700773dd401dc493007704e422e402f800600be012802f82562f0a016cbc701910036014800d97a200365e3800d979200360d8800d80060036252800d88ee0036215800d8476003622a800d88a60036180800d840a00365e7800d801a00b65f0802d803200b62db802d821a148a012cbc70d8900365cf807c80072f1c001c6c50007000c006c1a7001b2f2c006c00d004b00a4012cbd1004b2f1c012cbc9004b2f0c012c653004b04a4012cbd9004b16a4012cbcb004b2f0c012c653004b000c012c1a7004b00a4012cbd1004b2f1c012cbc9004b06c4012cadd004b10ac012c3cf004b175c012cbd7004b2f04012c5f7004b0464012c113004b0004012c46b004b2b0c012cac9004b021404440038052000e5e88003978e000e11d80038602000e16380039792000e0d880039796000e56d8003801a000e252800388ee000e02580038bae000e5e1800397ae000e3298003805e000e220800397c2000e5e0800381c6000e0268003809e000e0018520801b2f2c006cbc7001b0034012c6c5178500365e3800d805200365e8800d84760036012800d834e0036102800d979e0036180800d97920036117800d894a003623b800d86260036215800d8ca600362eb800d97ae003612d800d842200365e0800d814200360da800d82320036071800d97b2003633e800d80160036268800d805a00365f0800d84560036006803b96b60b9a012cbc7004b2f24012c04b004b2f0c012c653004b009401dc12917b100965e38025805200965e88025809600965e180258ca600962eb802597ae00962158025878600965e48025879e0096252802588ee009611d8025899e0096264802595ba00965e080258bee0096056802581c600962a38025873a0096235802581de00965ad8025969e00960748025804a00ee032862a806302ac01d401397c2004e1d6801384b2004e2a1801387a2004e5e480138052004e5e88013802600c6018803d858a00f6285803d863600f62c9803d80c6003a01ccbc90073015423a402197a20086180844080172f2c005c00b00432f5c010c3cb17bd002e121800b807a002e009800b8662002e0d3800b879e002e010800b80162f7a010cbc30043194c010c05b00432054010c0a300430d3c010c7fd00432b7408e400b8032002e01e800b97a2002e121800b8026002e5e1800b978e002e198800b8ca6002e0d3800b8252002e5ec800b858a002e228800b8072002e0058021958e0086035802180a2008622d802180e20086012868680330064010c02900432f1c010cbd1004308ec1984019984600665e38019804200665e88019847600662288019978600665e58019858a006629c801980be00665e7801997be00660178019894a00662cd80198a5a006626e801980322f02017c02f17bd01f6073807d83621a8a03cc12917b1016e5e4805a80c31004030cbe100c30de4030c23b00c31294030c4d100c314b4030c01f00c3155c06a405b81de016e030805b9796016e5e0805b8196016a033c067015d01865e7806197960186030807980f201f6077807d805201f6102807d834e) (ReplayFast.packedGroup 5 0x2a4009c0ff00272a3c009c127002702dc009c9fb00270184009c63500272b1c009caf1002708040a3401183ea004627b801180a60762007c259001f01cc007c0c5001f116c007c2b5001f0bb40c34001978e0006014800197a200065e48001801e000600c8001801600065f08001800a00065e180018006000612c8001894a000611d80018022000603980018362000622d8001828200065e080018002004e09080139792004e0718013906e004e2508013836a0e72008cbc7002300a4008cbd10023003c008c01900230014008cbc30023000c008c25900231294008c23b00231404008cbc100232f2c008cbc90023038c008c00100230484008c739002320dc01c400f801a003e001800f84b2003e5e3800f8052003e5e8800f9792003e11d800f979e003e009800f8022003e02f800f81f6003a009c00500272f0c009c653179500465e480118022004e0718bc080232f3c008c01900230de4008c00b00232f84008c00500232f0c008c00300230964008cbc7002300a4008cbd100232f24008c4a5002308ec008c05f002301cc008c013002306c4008c0b30023019c008c45b00230504008c043002301ec008c01d00230adc008c06b002307b4008c1b500232f04008c46900231284008c14700230d84008c6230023023c008c095002301dc008c09f002315bc008c2730023030c008c21f0023045c008c7cd00230044010c4ad004310cc010c0c7031500765e3801d805200765e8801d84760076001801d800a00765e7801d80be007612c801d97920076006801d801e0076059801d894a007600c801d86f20076005801d97c20076039801d8086007603d801d814a00765e1801d902a2f2a00ccbc7003300a400cc00300332f4400ccbc90033096400cc00b00332f8400ccbd90033004c00cc00500332f0c00cc0f7003308ec00cc5a10033006c0944013836203aa005cbc7001700a4005cbd100172f24005c4a5001714fc005c00b002706c4009cbcb002704645e0400d978e0036014800d97a20036252800d8476003618d800d8006003612c800d88820036183800d860200362d0800d806e0036650800d97c20036178800d887a14fa002c005001b2f1c006c029001b2f44006cbc9001b08ec006cbcb001b036c006c003001b0964006c4a5001b0d9c006c3d1001b06cc006c257001b081c006c06d001b0c04006cbcf001b11a4006c013001b14fc006c02b001b096c006c59b001b0b34006c123001b2f04006cbd9001b038c006c501001b01d4006c059001b00e4006caaf008900165e38005805200165e880059792001611d80059796001606d80058006001612c8005894a))) (q (ReplayFast.packedGroup 4 0x261e7800989a20026069800984b2002601180098d2e00262e98009816e002604e8009958e0182003c0070013076c004c02900132f44004c01900132f1c004c4a5001308ec004c0030013002c004cbe100130014004cbc300130004004c01b0013069c004c20500130374004c37900130054004c3010013003c004c4d1001301d4004c40100131174004c03300131404004caaf0013005c004cbd700130104004c437001314bc004c2c100130b0c004cbcb0013034c004cbc9001307d4004c5e100130044004c1b5001301ec004cbc100130284004c4ff0013038c004c5d300130514004c36100130124004c8b70013007c21640078052001e5e880078032001e5e38007894a001e11d80078006001e005800797c2001e00280079786001e00080078036001e0d38007840a001e06e800786f2001e00a80078602001e007800789a2001e03a80078802001e22e80078066001e2808007955e001e00b800797ae001e2978007979e001e12c80078582001e02d8007801a001e16380079796001e018800781a6001e5e480078656001e21880078012001e0fa800789ee001e0da80079782001e085800781c6001e0038013847a00e2004c01700132f5c004c43700130f3c004c45d00131344004c01500132f84004cbc900130024009c0690027) (q (ReplayFast.packedGroup 2 0x1294000cbc90003000c000c00500032f0c000c00d0003002c000cbe100030064000c37900030004003c1a7000f006c003c0dd000f0814003c015000f2f3c003cbcb000f003c003c4d1000f1004003c501000f01d4003c007001301a4004c00900231ce45e04009834e002606e8009802e00265eb8009886e) (ReplayFast.packedGroup 0 0xbdf00032f1c000c02900032f44000c23b0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000100001000000000100020002000000000190100000000010 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000100001000000000100020002000000000190100000000010 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000100001000000000100020002000000000190100000000010 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [4, 44, 52, 55, 56, 97, 113, 128, 168, 188, 248, 253] 0x2100000000000000100001000000000100020002000000000190100000000010 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 2 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 1) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 1 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
