import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xced96242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1408d0)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1318b2)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x14e86c)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xe7dc838e)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14f69728c)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x138840)) (leaf 0x1181c7)) (.fork (leaf 0x16a2744a893) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xdcdb224a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x144e82286)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x110619430)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x15587a)) (leaf 0xba16c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0xf7de825a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x15deb4566)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x12c651278)) (leaf 0x1ae35469853)) (.fork (leaf 0x17627c4d893) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 42 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 27 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 49 5 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xd5da4346)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13ee76282)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x10ae0e41a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x176ee62a2)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12b8a6)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x156ea6290)) (leaf 0x1fa3d472875))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x124e42274)) (leaf 0x1da374688cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe25bd24e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14968b514)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x115623444)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x2b7)) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xfedf63ea)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14c868)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x133e604be)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14227c4d897) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 10 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 25 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [126, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 33 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 28 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(start h 3 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 22 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 37 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xd259d338)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13be70280)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x108e0a264)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16fed829e)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x12a824)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x152e9e28e)) (leaf 0x3dc3f8780ef1d43385706e))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1398c2)) (leaf 0x1b234464889)) (.fork (leaf 0x16e2644b893) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xdf5b736c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x144858)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11361f26a)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x188f0a2ac)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xfbdf025c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x160eba296)) (leaf 0x2023fc7d8df))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x130e5a27a)) (leaf 0x1b235462895)) (.fork (leaf 0x1ba2844e895) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 25 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 46 4 (by decide))⟩,(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 28 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 21 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 50 4 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 36 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xd9dac248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x141e7c284)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x10de14266)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x153876)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xf3de0258)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x15a6ad292)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x128649276)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1722844c889) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1288a0)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x14c691520)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x118e2a26c)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1a228448889) (leaf 0x1ee39c5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1025fd260)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x165ec4586)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x109151) (leaf 0x136e664ca)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 26 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 34 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 29 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 23 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(bitC h 39 0 4 (by decide)),(prev h 38 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xd0d9a244)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13ae6e280)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x106605262)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x16ced229c)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe9dcc252)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x150e9a28c)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x11ee36270)) (leaf 0x1d232463889)) (.fork (leaf 0x1aa2744c895) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x12681c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x145e84286)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11161b434)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x185703604)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12e82c)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x15eeb656a)) (leaf 0x2023f47d8bd))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13d84a)) (leaf 0x1aa34c62895)) (.fork (leaf 0x17a2744d895) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 53 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 16 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 31 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 27 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 49 7 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xd7da8248)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1428d4)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10ce12266)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19224444809) (leaf 0x152874)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf1ddc256)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1498e2)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x126645274)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1b22644b889) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xe3dc024e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x14b68f28a)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x11762726c)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x14224446889) (leaf 0x2bf)) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1005f93f0)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x164ec2582)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x134e624c2)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1be2844f88f) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 26 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(inc h 33 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 44 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(inc h 29 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(start h 7 (by decide))⟩,(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(prev h 22 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 51 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 37 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0xd45a1246)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13d673282)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x109e0c416)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x172ede2a0)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xeddd4254)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x148860)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0x122e3e272)) (leaf 0x1a23346584d)) (.fork (leaf 0x16e27c4b893) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe05b9370)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x148689510)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x114621440)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x13e23c4580f) (leaf 0x18c7112ae)) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12f82e)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x161ebc296)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x132e5e27c)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 25 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(inc h 32 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 43 4 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 28 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 71 [69, 79, 7] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 50 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 37 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xdbdb024a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x142e7e284)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x134838)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x154878)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xf5de4258)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x15ceb2294)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x12a64d276)) (leaf 0x1e234466851)) (.fork (leaf 0x13e2744d893) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xe6dc6250)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14d693524)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x11ae2e26e)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1a625449883) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1035ff260)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x168eca29a)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x137e684ce)) (leaf 0x1b235c64859)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 49 3 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 30 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 23 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x122814)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13a66d280)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x105e04262)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x104177) (leaf 0x16bed029c)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1298a2)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14fe9828c)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11de34270)) (leaf 0x1a232463889)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1b235c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xdd5b324a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x10aa13) (leaf 0x145683286)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x110e1a432)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x184f022aa)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf8dea25a)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x15e6b5568)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12d653278)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x17627c4d81b) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 31 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 27 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 20 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 49 6 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 35 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x124818)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13f6774ec)) (leaf 0x3c43c8750e61c630851062))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1338b6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1776e72a2)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf0dda256)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x157ea8290)) (leaf 0x1fa3d46a875))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x125643484)) (leaf 0x1ba3344684d)) (.fork (leaf 0x1422644b889) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xe2dbe37a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x149e8c516)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1368bc)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x16224447889) (leaf 0x2bb)) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xff5f73ec)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1646c1580)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1346614c0)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x17e2844f897) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 40 7 (by decide))⟩,(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [126, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 33 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(start h 5 (by decide))⟩,(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 22 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 51 4 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 37 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x123816)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x141852)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10960b414)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x150870)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xecdd2254)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10a169) (leaf 0x153ea028e)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x121e3c272)) (leaf 0x1d236464889)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xdfdb836e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x147e88288)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x113e2043e)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1578fe)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xfc5f13e0)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1616bb296)) (leaf 0x2023fc7b8df))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13e84c)) (leaf 0x1ea3544a855)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 17 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 32 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 13 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 43 3 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 28 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 21 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x12589a)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14267d284)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10e615266)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19623445883) (leaf 0x17def42a6)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf4de2258)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15b6af292)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x12964b276)) (leaf 0x1a233464851)) (.fork (leaf 0x1b22e44c889) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe65c5250)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14ce92522)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1378be)) (leaf 0x1ae324638c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x102dfe260)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1686c929a)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1376674cc)) (leaf 0x1b235c6a899)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 26 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 23 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xd1d9c244)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13b66f280)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x107607262)) (leaf 0x17e2f45d8b3)) (.fork (.fork (leaf 0x102a03) (leaf 0x14f8ee)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xeadce252)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1478de)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x11fe38270)) (leaf 0x1b232462889)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0xdedb624c)) (leaf 0x1171a7)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x146685286)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x111e1c436)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1568fc)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xfb5ef25c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x14b8e6)) (leaf 0x2023fc7d8f7))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12fe5827a)) (leaf 0x1ea35469855)) (.fork (leaf 0x13a26c4681d) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 24 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 54 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 31 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 42 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 36 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xd8daa248)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x14167b284)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x10d613266)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x17a6ed2a4)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x12c828)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x159eac292)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0x13b846)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1722644a889) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xe45c124e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x14be9051e)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x117e2826c)) (leaf 0x1ca33462845)) (.fork (leaf 0x1a224446889) (leaf 0x17e2dc578a7)))) (.fork (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1308b0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1656c3584)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x13666527e)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13e26c4b88f) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 26 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 34 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 44 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 38 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xd55a3246)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13de744e6)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x10a60d418)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x173ee02a0)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xeedd63aa)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x155ea4290)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x13a844)) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe0dba372)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x148e8a512)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x114e22442)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x2b3)) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xfe5f525e)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1626bd296)) (leaf 0x2023e460881))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13365f4bc)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 25 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 47 3 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 13 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 43 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 28 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(start h 1 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 22 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 37 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xdc5b124a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x10615d) (leaf 0x143856)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x10fe18268)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x1816fb2a8)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12d8aa)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x15d6b3564)) (leaf 0x3f43f87e0fb1e43a86d07a))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x13c8c8)) (leaf 0x1ae354698c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe75c738c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1468dc)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x11be3026e)) (leaf 0x1ce35c63847)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x103e003fe)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1696cb29a)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x1386694d0)) (leaf 0x1c23646a899)) (.fork (leaf 0x14227c4e899) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 42 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 27 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 49 4 (by decide))⟩,(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 15 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xcf597242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x139e6c280)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x105603262)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14e8ec)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x129822)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14f69752c)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1388c0)) (leaf 0x19231c62889)) (.fork (leaf 0x1aa2744a893) (leaf 0x1ee39c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xdcdb2362)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x144e82502)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x110e1a268)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1558fa)) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xf85e925a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x108a0f) (leaf 0x15e6b5294)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12ce52278)) (leaf 0x1ba354698c5)) (.fork (leaf 0x17627c4d88b) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 39 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 45 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 42 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 27 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 49 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 35 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd65a5348)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13f677282)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x133836)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x176ee65ca)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf05d9256)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1576a7290)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x125643274)) (leaf 0x19a3144684d)) (.fork (leaf 0x13225c4a889) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xe2dbe24e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x149e8c288)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13683c)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x2b9)) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xff5f725e)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14c8e8)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13466127c)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14227c4b88f) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 10 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 33 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 14 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(start h 4 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 37 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xd2d9e33a)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13be704de)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10960b264)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1706d929e)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12a8a4)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x102169) (leaf 0x15369f28e)) (leaf 0x1101ef))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x12163b272)) (leaf 0x1d234464889)) (.fork (leaf 0x16e27c4c897) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xdfdb824c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1448d8)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x113e2026a)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x15787e)) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xfbdf03de)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x160eba572)) (leaf 0x2023fc7b8ef))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13165b27a)) (leaf 0x1ea3646a895)) (.fork (leaf 0x17a2844e81d) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(inc h 32 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 13 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 28 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 21 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 50 4 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x12581a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x141e7c4f6)) (leaf 0x1ca38c52865))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x10de14426)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1538f6)) (leaf 0xea1cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xf45e1258)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x15aeae292)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x128e4a276)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1b22844c889) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x14ce9228a)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x13783e)) (leaf 0x10e1c5)) (.fork (leaf 0x1a22c448889) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1025fd3f8)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14d8ea)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x13766727e)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 26 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 30 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 23 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xd159b244)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13ae6e4da)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x106e06262)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x14f86e)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xea5cd252)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14785e)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11f637270)) (leaf 0x1a232462889)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x12689c)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xce19431843) (leaf 0x145e84506)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x111e1c268)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x15687c)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xfadee25c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x14b866)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12f65727a)) (leaf 0x1ea35469895)) (.fork (leaf 0x1ba2744d895) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 31 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 13 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 42 6 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 27 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 36 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xd85a9248)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x140e7a284)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10ce12422)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1528f4)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf25dd256)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1596ab292)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x104147) (leaf 0x126e46274)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1422644a889) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0xe3dc037e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x14be9028a)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11762744c)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x16224446889) (leaf 0x63e)) (leaf 0x1ea3945a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x130830)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1656c3298)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13f8ce)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1be2fc5089f) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 41 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 26 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 48 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 1 (by decide)),(inc h 33 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 29 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(finish h)⟩,(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(pinD h 23 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0xd4da2246)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13de74282)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x10a60d264)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1736df2a0)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xee5d53a8)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1488e0)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x12363f272)) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ae27c4b893) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xe0dba24c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x148e8a288)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x114e2226a)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x18ff1862e)) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12f8ae)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x161ebc576)) (leaf 0x2023f460881))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13365f27c)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 25 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 32 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 43 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 37 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xdbdb035e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x142e7e4fa)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1348b8)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1548f8)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x12d82a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x15d6b3294)) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x13c848)) (leaf 0x1a233448851)) (.fork (leaf 0x17627c4e89b) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xe6dc638a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14685c)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11b62f26e)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1a626c49883) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1035ff3fc)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x168eca592)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x13866927e)) (leaf 0x1b235c4c859)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 49 4 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 30 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 23 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x122894)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13a66d4d8)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x105e04406)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x106a0b) (leaf 0x16c6d129c)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xe95cb252)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x15069928c)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x11e635270)) (leaf 0x1b232463889)) (.fork (leaf 0x16a2744c895) (leaf 0x1d239c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0xdd5b3364)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x145683504)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11161b268)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1857032aa)) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf95eb25a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x15eeb6294)) (leaf 0x2023f47d8dd))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12de54278)) (leaf 0x1ba35469855)) (.fork (leaf 0x1422744d895) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 53 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 16 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 31 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 27 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 20 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 49 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x124898)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x142854)) (leaf 0x1181e3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10c611266)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1776e75cc)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xf15db256)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x149862)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x125e44274)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1722644b889) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xe35bf24e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1458da)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x116e2626c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x2bd)) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xffdf83ee)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x164ec2298)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x134e6227c)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x17e2844f88f) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 48 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 33 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(inc h 29 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(start h 6 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 22 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 51 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 37 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x123896)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1418d2)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x109e0c264)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x20220438861) (leaf 0x1508f0)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xed5d3254)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1546a128e)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x12263d272)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xe05b924c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x148689288)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11462126a)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x18bf102ae)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xfcdf225c)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1616bb574)) (leaf 0x2023fc778df))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e8cc)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 17 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(inc h 32 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 13 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 43 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 28 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 50 5 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xdb5af24a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10e615428)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x17e6f52a6)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf55e3258)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14a864)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x129e4c276)) (leaf 0x1c234466851)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14d69328a)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11a62d26e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x16625449883) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x102dfe3fa)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1686c9590)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x137e6827e)) (leaf 0x1b235c6a859)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 26 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 30 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 23 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 52 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xd1d9c336)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13b66f4dc)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1328b4)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0x104a07) (leaf 0x16f6d729e)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xeb5cf252)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x15269d28e)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x139842)) (leaf 0x1d232462889)) (.fork (leaf 0x1aa2744a815) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xdf5b724c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe619431843) (leaf 0x146685508)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x13583a)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1887092ac)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xfb5ef3dc)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x1606b9296)) (leaf 0x2023fc7d8ef))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13065927a)) (leaf 0x1aa34c4a855)) (.fork (leaf 0x17a2844e895) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 46 3 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 21 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 50 3 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 36 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xd95ab248)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14167b4f4)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10d613424)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x17aeee2a4)) (leaf 0xde1ac1782b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x12c8a8)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x10616d) (leaf 0x159eac556)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x13b8c6)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1b22644a889) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x128820)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x14c69128a)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x11862926c)) (leaf 0x1ca35462845)) (.fork (leaf 0x16228448889) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x101dfc260)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x165ec4298)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x136e6627e)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1be27c4d88f) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 26 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 48 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(inc h 23 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xd5da4246)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13e675282)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10ae0e264)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1518f2)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12b826)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1566a5290)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a8c4)) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12781e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14968b288)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11562326a)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x10d18f) (leaf 0x2b5)) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xfedf625e)) (leaf 0x1722dc59837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1626bd578)) (leaf 0x2023c460881))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x133e6027c)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 25 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 43 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 28 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(start h 2 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 22 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 50 7 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 37 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xdc5b1360)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x144681286)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x110619268)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x181efc2a8)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xf75e725a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x15deb4294)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12be50278)) (leaf 0x1ae35469893)) (.fork (leaf 0x1762744d893) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xe7dc8250)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14ee9628c)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x11c63126e)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1aa2644a893) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x131832)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1696cb594)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x140850)) (leaf 0x1b235464859)) (.fork (leaf 0x14227c4e891) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 42 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 27 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 49 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 35 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 15 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 45 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 30 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x327a69ccb5b16d53316662899a9a6f33144cc4d35998a265a699ccc5132934c6662899299af335c45c4d2f99ae22da696ccd7116934ae66b88b29a53335c4584cc3998622aa693ccc31151349666188a69a47330c4524d219986228a663ccc7111d347e663888c9a3b331c4454d1b998e222268cccc7110d345e671887e9a2b33344174d13999a20b2688cccd1055343e66688289a1b33644064cd399a61ff2685ccd30ff5335666a87ee999333543f64cdf8fbe337c66487d09a13337c3e64d078dd215fa682c6e90895340e374835c9a031b9c0d34cff8dc6064267ec6e3031d33ee37180be99f31b9c0364cf78dce011a67ac22d0df533ce113821c99e31bbc15a82bf0dfa33be21c849699db126c216847a99d71034207870c99d3159c336863c99cf159c336859699cb26b42be89ae998b263c6548990997f03c43774cc188f61d4c23c4ccf900a201c665c38f00ce1be2663c883194e2212661c89f114233466688445088e1bc406a86fc99a31bbc06880d30de2112437e4cd7915a32bc4574cdd90e221bc42487291095338e671885f10d9338e6718cdd199a20c466d882319ae204c669880319a2330c6638ccb199e330465f8b6916ce1e4a65fccbf0f41330666087ae999f333c3dc4ccb99961f1a663ccc70fad330e66187e699a333443fa4cdd999a336c66c8cd319aa21144238835105e207c4108817101e1ff43f78cdd199233143e787d10f961efc60087bc99bb1f7c66e87da99c7333466d8cd910b62174424884b19c221044178821101a2014391880699c3212c42488330e4e20d266fccdf0f76328c3de4cdf998a1efa66ec3ed0dd933364128cad104d336e66c8cd71021336666c8cdb199a332466287e10fc61f6c3e787d10f961efc5ff87bc99b733543f84cd999a61ffa66bccd719aa33443f94cd799a6200266ac7e919561faa669c7f7194a1fe2668ccc3199a1f92661ccc719861f52663cccb198e1f12665cccf19961eda667cccf19a22d9c5b2879099a332fc3cf4ccf99821eb2666ccc319921f4a661ccc719861f0a663cccb198e1ed2665cccb199a2d945b1878e999b32fc3ce4ccb99821eaa664ccc3198a1f02661ccc719861eca663ccc719922d8c5b0878c999332fc3cd4cc799821ea2662ccc30f6233146638b5f16ba1e22663ccbf0f2d331666087a49987330c6628b6116be1e2a662ccbf0f31330e3d38cc18dce1e8a65fc6e30f2932f60048751001532ee004874f001532e6004874d001532de004874b001532d60048745001532ce0048739001532c6002871d000d32be002871b000d32b60028719000d32ae0028717000d32a600087150005329e00087130005329600087110005328e000870f0005328637486e50e11327e37386e30e0d327637286e90e09326e37186e70e05326600586e10011325e00586df0011325600586dd0011324e00586db0011324600586d90011323e36b800a991b1b540054c8b8da6002a644c6d10015321e367800a990b1b340054c838d92002a640c6c7001531fe362800a98fb1aec0054c7b8d2a002a63cc595000d31de2c9800698eb16440034c738b1e001a638c58d000d31be2c5800698db16240034c6b8b0e001a634c585000d319e2c1800698cb15640014c638aae000a630c5550005317e2a9800298bb15440014c5b8a9e000a62cc54d0005315e2a5800298ab11840034c5388be001a628c45d000d313e22d8006989b11640034c4b88ae001a624c455000d311e2298006988b11440034c43889e001a620c425000530fe2118002987b10840014c3b883e000a61cc3b5000d30de1d98006986b0ec40034c33875e001a618c3ad000d30be1d58006985b0ea40034c2b874e001a614c3a5000d309e1d18006984b0dec0014c2386f2000a610c3770005307e1b98006983b0dc40034c1b86de001a60cc36d000d305e1b58006982b0da40034c1386ce001a608c365000d303e1b18006981b0d840034c0b867a000a604c33b0005301e19c8002980b0cdc0014c03866a000a600c33300052ffe198800297fb001c197800497f7001c196800497f3001c195800497ef001c194800497eb001c193800497e7001c192800497e3000c191800097df000c190800097db000c18f800097d7000c18e800097d3000c18d800097cf000c18c800097cb002418b800a97c7002418a800a97c30c2c0044bdf861200225eec2c900112f6e163800897b30b140044bd7837600125eac1b900092f4e0db800497a306d40024bcf836600125e6c1b100092f2e0d78004979305e40004bc782ee00025e2c17500012f0e0b98000978305bc0044bbf82da00225dec0df00092eee06e80049773036c0024bb781b200125dac0d700092ece05a8000976302cc0004baf816200025d6c0af00012eae0568000975302040024ba780fe00125d2c07d00092e8e03d8004974301e40024b9f80ee00125cec07500092e6e03980049733016c0004b9780b200025cac05700092e4e02a80049723014c0024b8f80a200125c6c04f00092e2e0178000971300b40004b87805600025c2c02900012e0e0028027000d2e060028025000d2dfe0028023000d2df60028021000d2dee002801f000d2de6002801d000d2dde000801700052dd6000801500052dce000801300052dc6000801100052dbe000800f00052db6000800d0005) (q (ReplayFast.packedGroup 6 0xf743754dc18a5a02626d1c283050a327a5dfc26104be326a6fac6f703b618743764c638b6a16ec6504df98df217743c085de98531bb41fa8c2907e12ed637e8bb5177a09ea62cc5d90df1376e0a08c9e9843106c20e870c9b4319bc33586690cda328420b84190e193676570867115c536be2ff86031941361e0908721024935e624886ee9aef0e0c1eb4def8a0213f43864ddf892e1d6424a4b8f8bf617e46504dbf885e190a5c3c72b01e92e1601a86f500661bac5c8803719562e145c38ca31b7e2e3c37686851bbe37bc6c186f71aee35e40ea86fd0d1e15f421786eb0dea361c3808ddf1b5e367437e86851b0636846bf8ca10852308466884430de204346ed86f10dea361c63986fd19961c0462c855b0b52169c6fc8c630b6616c437f86670df60bf409a81331bea2efc35586af0e1a10046d14ddb993a0e0c6ed86f89843308437a8dc10ab6318c2d44c21993a30841dc8dfc9bdf1bbc5c28b8f1722373c37f4d9d8dd60e246ed86f898470e2437c4deb83aa1bda6fdc8f11209372e49c8145127536062bc8c3d8bda1d7c2f34b8f806a1bd401986eb006e32ac5c48b8719461a146ef8b8f1b0610bc61e86ed0dea1c0434286eb1b0236bc6bf8da10c3a1bc46ef8d83073e372c6bf8c591aca37ec37b4dcb9842372c2798deb1942371c2f58c23085232725c7cb87171200cc01a8b91171e00dc6558b851b3a37bc37a87010d0a1bac6ef8db718861bc437786f70dfe36cc15e8de304c6094c37e86b31be537f637984650a4937ee6bd86fc987b1bdc376861d0e0230f46bdc6ff04a60ad46f14c3d8dea1c043758d811b5e36846ef86f30dea1a146bf86fd187a360c37584650776372423b840107fa100c2508ca11af631cc6e387010dea31642ad85ed0b521abc17e86ab18c61c3437f87010a3e31fc6be86409bf3134421a814502420ba41758df78bc21be26facdf50e0135ee2148c9c987b0e6c6118d649843308461e8c9c9beb37d412686410d3a1a846bd86f89beb1c0416a82db03ea1be435285e09afb09346be4df19be21bfa6f9c57d0cc137c612982b71bc537be37587010dea36043768daf0dea1a1430e86f10dde0e7c37b8def1afe1bc435985e50afa36cc37f4def8dfa0b0407a81d704e2378a62cc6f518b231842d44ded8bda1d842f54deb8dd630d461883d49bcf379c3754de98852109a6f2cde50dfd379e1f183ed07b1379614b8747053533c615e8cf09bc70a5c37f4d9b962a32dc58b4d9d8dee1bbc5c78b89170a36743958d9a9bc32b8457186730cea32826dfcdd91b7d377e29686f29bbb32842b285e09bb71bec10f8741043537661d086ec9baf288c51c4cb5953232d454d4dc3966a370a6eacd550bcd374e12982d49ba31d0c16d4d8b89e61bc267cc24d05ad36fe6df8b91170a2df45bc8b7116da33e46c58071058606b26e7c6f7057a07526e0cdc718e630fa65cccb9167d370e65c8b3c9b7f1bb430e8dbe9b7b19ac334870c9b7f00d437a86850dfe36fc6de86ed074200cc37580371b42370c6e0842f1b0537066e086f29b4314fc3794dc1806e00d401986eb0dda0e846de8dbf1b8232ac6e48c2f194231cc6e38dc308ca11dc6d08d831b96328c5c486f71afe1c042f58c2318ca30fc15a8253052d373616e873305a930fe33186fc98cb319461f4dc59b8a0fda6e5cd991b86372a639c6f518e631dc2d34dcb8902121c23b4dc98dd614b41dd83d89b8f1bd46338c690b4d37061e583d11b8237163ac83f89b870f241e783f6989711dc62584749b7f36fc37f4d7f986635fa6e0c3cb07a20fda6dfc6ed16da2de41d08cf900e2006c0d686ef17222e245c28b7d16e21c0437b8db3057a340412982969aff35fc6504dbd8dda00d437a8033006e2e1c6d787009b771bdc15a81d69b5f36bc3754db987720df26dbcc53189e11ca6dac42f194136ce37b82bd03ad36c610e86fa9b5f36046ca86f29aff1bd46bf8c750b4d36b625c84269b570ba416c4d9f8d66367a6bfcc331afd36a637782bd1ac5369e24e84a10e193696570828715c5368e24e854899732ce465c8b3a9b3336643764c43988631142394da18dda12142418d989b3f110c2744d9b8dde366c07a4d9d8dde358c6cdc2bd0dfd36661f8876307e5365e61c8ca09b2b1bac29683bb07ad364e00c806e984b309464e4d91887a32726c7cc35189a32826c6c21b0df5362e6bb8d791a0334046c4c57d0df9361e30b8d85843e1bea61bcc371941360e23a877308e530fe61f8c9c9afb1c040868d7c9b031bec30686170df207d410e4d7f98e232825f2c23b17ca0ab26a1cd430df135f617382da9af707d416c4d798dee35dc39f81d49aef076437b4d758dde033c15b8cbe9ae70d2c24f847c9ae3178c63585e89adf033c13a4d6d8de2031c09d4d6b888232726b4c6ef087e12426b3c5790bc535962f587830bd1358e07986ee9ac30f6c3754d5f84a6357617c82d49ab70bf435c86f09aab17c46aa4d598df608ac10e8d5783fe080464d4d439a8617746aac5f51941354e1ef86ea9aa31bbc2498d4f0dfa094c15c829c9a9f1bbc24c876f0925353617c82fb09dd352612986fd049a098c3538d489a971aa416d4d498ad219b431d4d478b7a16fc64e4d4584561baa6a1c6f90bb231c42ee4d4183ee07cc64d4d3f99e61bea69ec1fd03f6326a69dc1dd03c6) (ReplayFast.packedGroup 6 0x2374690ce2d119534a643a8e289c5b38cc7168d291a4222544398d189c5b38b445f4e3390c2343641b884c9a1f1f2c6874e2f8f92343a69ccd391c5e34345a84e2f9c5e2d6269ccd391c6634345a74e339c5e2d5a6cdcd9b162638cc5844d9b9b362c7271dce3b162238cc5834e3b9b362c6a684cd09161e38cc5824d099b362c62664ccc91c6a2a5a664ccb51549342e6858e351529342e65a8aa2999f333c71a8a90999f32d454f4d1b9a36333c67289b8999f38dc4e34d1b9392274a691cd231a3633944db4d1b9c6e2712691c9c913a134966928d2319ca26d2691ce37138534964e489ce9a5b34b46928ce51365349671b89c09a5b27244e64cc5998a34b472d897e9a5b38e44c64d379a6e34b472d897c9a5b38e44c54d359a6a34b472d897a9a5b38e44c44d339a6634b472d89789a5b38e44c34d2b9a5634b468e88991a4934ae71688c29c5338a46958d231a36225a714ce2d1181343e6878e29199e342c6648d091c753c9e1a78cd30dd53c9612c86230df93c8e5858e4d16193c8653e8cf514f53c7e30e86ec9e3b329c07180c9016d399e1148e66994b32941bf837c9c471bbc24d8e229b43329402f805c9c4b127c7124de9994e37a2610c6690cd630846d04d778dd60efc6bb4db9994a36e2673ccb119cd357e6af87009e370a5c37f4cbd857632f412083129e331bac1ec875b1aa53c5e1c58cad0a1218041db4f1585b61c02789ccad01053c4624986ee9e1f12643774f0d85b61c02785c2d50e013c2616e87009e0f09d437e4f0589e21bc2781c4ed0de13c0627786f09dff13ac3784cb39966152277ec4970ddd3bee10586f89df3199c37e4ef78cc21bf277accb10b2d3bce33286fc997732ec1884ef184421bea777c3d70dd53bb61ea86ea9dd70f643754ee98a421bca773c51d0de53b9665683b69dc7177c37c4ee18bb61be2682ccd11a093b7e6ec86e700d53b76654817a9db7177437c4ed999560dd276bc5af0de93b5665380b69da7083437c4ed1841e1be2767ccaf08c53b36652805c9d97024c3754ec9812a1baa763c0970dd53b1604d86ea9d87071c37a4ec1994600c275fc0f50ddd3af613b86fc9d7709fc37e4eb984fa1bf275bc27b0df93ad665780e09d670a6437f4eb185361bfa757cca7084d3ab609a86f09d5704dc3784ea9996605c2753c1390de13a960e786f49d47073437a4ea183921bd274fc29d0dfd3a762d386f49d3716a437a4e9999761b2a74bc5ad0de93a560ed86f69d27074c37b4e918a461bca747c2d70e013a361fb86ec9d1732941be4e8987f61bb2743c3f10dd93a161fc86ec9d070fcc3764e818a4a1bca73fc3f50dd939f628f86f29cf7146c3794e3f8d0a380c31c4cd3807a0d4437a4d1d9a3a334c43c887b19ba38fc669887910de21c420286ec9c7f1bac42f8863109e38fc73cc833106a022437d4cd390be334a73bca51171e294a73ac0fd02021c2a739c2311b0932fe37780e3019232fa6e4c6eb069a3722738c8eb094623b2677c6ef093633ba709c6ef1a9e384c24f8ca09cdf17f4300870c9c7738ec3ee4cd399a6219a718ce31165d39b67188b2c999f333c4044e299c522062735c6f90ad6183c2ec4e698b561bd2733c6f9045608c437a856b0bc139964ff81e51401398e49c84fb1275398652885f714a5397e377853f06aa126272eccb1193d396e4ba8ccd12e539664a38949127224ec49687371249395e27486f09cab1bec10d87250441394e0e586f49ca314fc28d4e4f8a521472726c2bf0ded392e067827c9c931bd40e7871f0395391e15b82969c8b03dc3774e43819a032c378853b0ddd39062f985ef0e1935766ae87009a2f1bac04e871f0131338637d8223047e0882666c6f30a861bb266dc2430dda33661cf83f09b9b37343804ce38dde110c6bc4d13842217dc37c4d1586b6331e0eb86f6998709e437e4cd799460cfa66fc9ff03da280271ece3d19be335c6618d1f113a331c68a8d1319c6336466d8ccd10fe22046708d17106a20cc438886f100a201c04583c70dd5345e40688211a2e20d4438881707c21bb268bc82f103a20b4421885710be21a2689cd13107a345c66e88529a2b345c66e8d1510ae21ac671888099bf38b44634e3d9192235a66ace2d1189347e68f8cd519a621ac71e8d1510b1335643e8cd310be219a669ce3d10aa214c6708e3f9a2220e271ecd111a2620fa688cd111c7a38fc6698cd51c76337a71fcccf101538f6714881a9c771bdc71d86ed0fb60d6c3ec4e3b8dde1f6c02287d89c73260465989829c6f26ec65889bc9c6b1bb4545861d151938ce5808689160538c65958e03165134365a58cbb169938be5a98cbd16a9345668988431a2a38a466d881e9a27344c7178ccf1a1938be714881c999f201466786eb00ca201a716c8bb0de611ac45e4ce58dee26bc4d68ce5034a1bf2715c93902b224ea714c8151bb2205a713c5690bc138961a3847c9c4710e424a4e2198da319c31b4e1f8c1618143864c238dd608b41138c231ac138761f28d609c372b841448ae29c33307c6504e178c7a1e0431f4e158bae1be2709c6ef1af231142494e1182761bc2707c6ff056a0a72706c2d90e01382e29f83f09c1332c433e82909c0f11ac3794e0584061bea701c2eb0e01380637683f5185237fe1ff8ca09be704240858c9a98870a8c154870a9b6f))) (q (ReplayFast.packedGroup 6 0x1c3282ec6ef093610dc787505b873e13d282cc1e7193d415e24d842d19da1d5c23e505589363282829cca7193941466178c271d05413e56a8ae6a09b23ac08188eca09724e4281893a9c5339c446d8f4499bb0e6472b4d1d9a3a3374714504993be27ca823c8eb096223b2822cae10cfe2b8a820cd55187a35942bb9040a087355461e5041872a3282661c6fd19861cfc75c503f8bea0e542f4503d957e2b5281dc505194140e666a8d26a0531bbc6718443205140de4878916a06b314477e50339272141449d4daf94a236bc5295031985a309c76d502f814a327a623cf01188e395a619cdf718663162816c6fd159a36947bb8ad915d64042815c99d0ada267a7cdca7b1f3629f2814cc111df93f5e37884f71fad409e1c28c9ca04b21c443780a3014e327a757ceaf1939408e5248a5ea04326747ed899ea03f0ad474f501d83463b7260acc15181a3a0a80dcd550bd140661148db0982f11d460b847aa02f1d9c23b50159586404e56c8aea9a27344c64f50119efe3d2465c8f4d19aa370c693500f886611ca806cc13183a3a0a805c4f91941402648b892c9f673ecc37f4e699cd21df474b4c378dda0e7c2f48d71186e3a32803c4f91e0140161a28c9c989f18e46278640a0071bc421b84f71e09400662a8c491e093ffe744875f1cfd3ff62b58c199d36306476b4ddd8df2350c6aa838b1bb93fee37683fd072a3a327fcc2e91d1d3fde37c856b0d4e31627fac6f5069a1a1474d4ff387363a2a7f8c6eb0c1a0d34375838d0a663bba7f7c2bd1bc53fb615882a11d3d3fae2b584331c7d3fa63788443073e1acc72b4fe7983a30647754fe58dd60ff41c38d609f7f358c7df4fe388661a2431f4fb59f6a1bc2611c6f90d4e39aa6a2cd4504560ff46114fe18a5237f27efc5a10b3e19027eec085010e326a7edc56f03121be2755cead0e563aaa7eccc9d1f9e335a7ebc43b1e0931f663e870c9fab02ac054870a9fa71c04701810d1c193f4673d87751dd13f3e237846d19393f366148e7f183a358a7e5cdf10ddd3f26234846719393f1e1a28cd69f8b3a8439e8ea2985730ac61a8e8c9f871a9c2b5863a9bd3119c6f44fc18dd60e241fe8d609f7f190431f85671f7b10c46504fbb8c3e188464e4fb98a52381c7404fb7854e3eca7dac39309f2362c3b88f009be7326c6f98f1c9ac719b43378ca09997332c3754b878dde2e1c6b14f9f810e3e7a7d9ceb30e5e3a7a7d8c16102c61c2a7d7c1811db93eb638082e9022638327d5c53d0de13ea608b8fa7822a326a7d2c70105ce04447474ed581923b527d1c25d04b6326a7d0c0631df53e7e01c80e51d813e761e08e8a9f3708dc30786f89f331bcc23285291d213e5e15386ff048e383a7cac5b503ca1bd2716cabb15ad3cae55d8ad0999f2ab45408cce9e67295c5354d33945a291a698ca2d148134b65028a1a9e63396c4f74f3593b627ba71bc9db13e938e671c8e369e7324fc4a94f3b927e256279ecf2912513cfe48989289e87244c4974d199a3224127a0c8cd11c934a669488de9e8b233446f4e359c6a2b947a28ace9c6b38d47a28ad29c6b38d47a08f43155d38d671a8abc9e833cdc6678f4115053cde79b8f3f14d93cde79b8f3d14b13cde79b8f3b14853cde79b8f39145d3cde6728f37143933966728f35140d339672d8ce513e1396e72d8f311a5a34c44d24e5b9cb62772798cf311a663ccc4b54f319e5e3cc44aa4f2f9e5a3cbc4a04f2d9e523cb44954f299e523cac48a4f299a323ca44834d199a4234644794d219a5234844704d299a5238b44674e4f8de6039c7274dad88da1884653843f085636b27c9c54708993e4636186929f1f1afc2b94f8d82d6030a7c5c24503e13e26122804c9f0f0b0c0254f85860e065a7c1c30701813e0618783049c630c3c0d54d0d861a0a4a719c30d0325344618681069a3b34746884e299a3a218c7148e3310ed34a668e8d291a1a21926cdcd9b1c613d2e7a58e309e9f366c7a74f7f9e963d3a7becadf15e13dee56e8af09ef32b7c5774f7795ba2bba7bacab515913dce55a8ac69ee329dc6644f6f949e29927b6ca4d14c93dae5278a629ed329345314f67944628ea7b2ca2514713d8e4fd8a109ec327f45084f5f93fa284a7aecd1b13cd33164af8cc49eb725846624f59926e252a7abc93512953d5649b894c9a3f243448f4e3d9c7a23f2688c8631a51347668e8d111075347641b88509a732d0c69c4d27968234e2697cb43168d33565a08b469ea73d4c4734e3d9ea638f44744d2b9a5623427a9cf5319aa34bc6938d1d1a3e226a7a9cd2b11a93d4669588d29a732d1469c4cb9966e32e2718cb271c613d3e5928e309cdb2c8c7364f4d964239b26cdcaff1b353d2e57e8d9a9c772bec71d4f4995f238ea684caf71a113d1e57a8d089e8b2ae471acf43155533265448cc89a172a1c6854cb5950a32d471a8a92996b32d45504f439e823d0c53f8e35151d3d0e65a8a9c9e8329a479fca551e7b28fc79dca2b1e73286479bca031e6b27b4672ce5b13b1346e4d58d1a9a4726a46914d25934e349271bc9a31a59396e6988e5b1c6e268467289b09c6f38dc4df4e5b9392272a662c971198934de4b78d369a6b25b469a4e3992d234ca698cf331a6238e44b38e5b12ed38e671c89849e672544798c93d1e5f249c796c9111e57240c794c8ef1a33) (q (ReplayFast.packedGroup 6 0x1c025cdc3c107863272745c3831d152ea62f187850bc92e865d08ba917363c4a76dcedb216a33d667a86f4a237446c37d51298a7a0eec7465127893610bc23d51259e3e36127d6cfad0dd9448e2b49010a243355465085770bd9447e1ac8e92a23b358c21d8ef6a237089c7784db78dd60e241fe8db69a3724e40a9893a9eab14f473d4f599eb23d5449c893b1262249439b892298fb3bac6178eee991b323463e4d259c063b2a85ec9ff140239942dc86f4982730746098e84a12b1bd462190949ee33dc485e4cc9999242f27b9ccc91ee534d669a8d249eeb3d4c47d50bda17a3dd279bd0bd158932d665a8a5714e1333e66790211a1e38bc79b4d239a46408468d89e8a233348c4f250bf9a46278a65accb5217d342e53a8d0aa22f0ef437651158d720c04378511382be14d4375506f878a1bb27d1cb751f453e8637c82ef1f414316379853f218942e65fa90b8a0d3092c8344fcb88ca381c7e54fe3854e3f8a7f0cfe10de541c625d83851f393ede7db86fe9b13393414e4e4b8dfa0be47254ea184b63a8270dcae115c6386c6c450b5a16a1be266eccdd0de131d663786f918ea41c48374e699cd21bd27e8cfd10de53f167e286f49f2f3e5c37f4e0d9c06383267ecfdb19f944467ed86e30319443e7ed86e3031544367ed86e50ae13d067a88f40a10f421c378510b8e022efc7475109977e3b72883c2530df944161538eb2a20729cc6854fa39f46419a880c34d1e4e3b0a87fc24f04a2326a87ec56b1fe943ee7b88f72973b367437e50efa1de398437c4fad9f5a0d6c3774b9b97362e740914d178dd6018468b4cff9fb633fa87cca5b21ef42fc5378cb4a1eb3eec70b4ba78cee2b8a755ceab0de12ea65d28ba902452e865d08ba70245415624f9054a1e7130425f8c9ca1e3314c65050ef94a208545294e998d3a3a62876c1eb0ded3cce7998cce9d231bcc232853b1d2143ae780876d1e052e8e08f8ba3024943a637889231cc6439e4968942a1370d3484d5015a17a40526edc13f1bb543960fa82e905bd3ae67838bcf1d71438e2178638a1c31bbc24d84371df93b2e38082f9021a3c525c9c6f120ea311c61b4d9f9b3e1bc2750c1fb0302419a72cc9491cb2248c4964dc59b8a1bb2825d04b206632826c4c28b0e1542de49c90b7127543368668d889ca71bd4729873b1d412e465c88b931d95437e85e8ac2a1bb0e2465050db8dfa0adc7834da9851a19c437e4fdb9fb615b437a4e578a7a395a77cc6fd1df21dbc77b4b958dee1bbc02082bd1bd62e546d44ccb80ca332a86cc63b0ed2190286bc0b9027e361a86ac5790af63c1a612c03b193d3e66379853b1f3130266048c611849306637d822903f236c276bced7183231d46504dff87fa37fa5dcc11f1772048a752c6f5030a3a92869c4330d1211d2868c6891d6133e638082e519f13eb602286f6a19f1c0486782611f5a2efa867c70105d23c3478481111a793eb669e8faca19b069437b50cb90be3472864c6fb1a824062863c2e91df5404637c90711dc1427e7918adb1efa427c80850c587763a02816cf232059430e79190109e973c8c7a54f719e423dc2667d02b1e42333a7a3cf231e8d32d67908cb49ea338bc7a84e39a04238e272dce2f2042343c72d89f49a4b40846924f2f9c5e343c79789589a4740846914f5da0423d72695ce2f1a553d4e7178f529e63343c71790211e613cf67178d0f1e793cb67178d0f1e5933966878e2f2042339450d4d299a1e38bc69450c19a1e38bc79789529a3338bc6878d189a4338bc6878d209a3b38bc6878d1c9e5338bc6878f29125d347e8408d1e9eff3c8c7bf4d9b9e46366a7a7cf231e9d38ee7918e3a9e933c8c7a44f75a0563dd27b9d02b1ee5342e7908d0a99933c8453c8cc8a17f40ac55850bda0562aca728ce510de542ee6e58946a1731bb45fb83551c0142c67128347093e42c285bc50b0a0e328285acee10efa3b6a859c47d21631da423b50af8dfe0af40728de29d931bac11580391d9142b637a80391f8942ae49c8157127542a637a81e300763a8a853c3970bcd4296438840510dd39e641988351cf20ef437550a3886a10cc09350a18142027c621509f95d62bb46ce8acd15a942761a1909b8a6611d284ccae120f22b8a84bcd0f1c5e34846fd8d191ce2236a84acea12127077c0f0870a9d8b34ec0cf8e9498b3018c0328c589d8f1bac76387211d89335e1a9834119ad4246571862915c22b8c3159079183611e2847c0610282049a846c9eb0dee2834507908b9cca27cc844c9d513bd420e65c8f4d1b86420a843ceff0eee395a66ec53d098233727cdc671051e1bf271ec5630c71420671788c9210238f2815c6ff154e3c945544e2f912210d44494f239e461bfa687cd0f1e4e38ba810d02120561bd2790ca7d14f642147908f9b0de9421683186eaa1072d2469c50819a563d4a83fc2b5053d41f615a8f06970b00fc5c28ec0a0f731c463385eaa0f319fc33e8ca0a0ef31d463485e497ff1ae47844e839822306c7415019a0321bea600cc0117fe3a1a83ace8d181e3a1a803c6f10726401a839c40108061c32838c75b1bed41be63a8c6f1dc141b637683fd07263a326dcc3991b7141ae34284331b0541a60c1906783423b72832cc7518d2179a831d0630c2e08d437a50638c261be2830c6ed073e366282fc409080e) (ReplayFast.packedGroup 6 0x3ce290ec9d70dea1bdc4f58e6523b1470e375838d080214c48e1521b93e6484290cd0e91b96250a84fca5f1462440c5228cc921f2427a90bc95b1a6d48565708fa715c53ba625b852b1dd1484e47a91c89d4b0774752521194124732907ccaf226548361c88ca49cf334ac7ba91cb123a46ac48c8e791e8a37ea905c1110226326a904c957240f42fc69a91ac9b7313046dc5205887619bc21884f71d9d480e6fd8918a403376475551ffa3e246b28ccc95b233147f66fd8f3e9b8727fc50090bd0b6e1c32736ce6d1b85464e8c98d2ca3f727844f951f9948a47de50491cd146147d64ff81e7140146e68b08cb1209543a648c892321d224b48dc51f3948a43e28f8c9571a6947be6fd8919125947b642486eb0dda217c8528f3ca1073d248414cf79f5a33da809cf7721be404c86151eb95c246f457151e99d5240be04f902ea3cf0e546b2515d82ba08e48ae51e5a3b234c28f1c6a30d361c328f0c15b1d51339664e9071873641c2728c53f1ca21de473e4f319e62339469691df9cca275265dc22f1975477617991db85c23c328eccf351a59475e2fa90b4a3ab1bd41158ec2a3a715a432151798e0207d48bc51a39272468c49d51d1868e0ffc78c51cf9bb22ea2684cf1f1ca9384e67786ef19420d547094e358aee30f2687c49b085a11f2810cdff1e31429e2fa90a69d1713047454f2186aa35e2745c39d1d1540ae1dd86ec9fef0e347fb4e2f827a38426dcc3831b7146562b491949e47448c86e4ccf895212b465051619272468449d50b99bfe42e41aa902d8ebe3a227b2cc0f18363c427fcc70103ea3fe28d7ccad1941470e78c8f27234e470c6b050cb873e1acc5d44f4d9e9a370a73cce79219546b68d691af1ec9427e8d78f37213e40b48b05039a35e46b481c519fa35a39e48cf8ccea12f467c73c9096a18746bc8614f53a35a467c73c8f531e4638bc8158f212042343c71a8d089a5b46b46964e5ba33e39e47a98e5a9e5f39e48cf8f2e9ecf46b47b34dd7a35a375a798ce79233e3cc279ece79233e3cf2796ce79233e3cb2694ce791a51430673c919f2181346673c919f1a31348673c8d209a3b39e468e4dfba33e37ea794d19f1cf23ca268fd19f1a3d42068cf9081121a248265cd1af1971370e8d78dc2a39b46b450f51cba33e242a8e4d19f1211471e8d68a209fef18347fb4f098e023c2439a8e8ea38b1bf421c866f187d402e27b900aa387418c7614ce5a33e46b473c89eb19c9420e8d78f4f210547066e58922a37f04347d58e7aa37b3e9c6569078a37745dc7f051b9928a46de4878f3ea36b467c73c88c91a3146ce0a7870a9e773cec69a51b19c0609a42b58640a35f46bc37e8b310d6a2cca8d7cb31222a2cca8d6c6fb142a46b450a85c1142d46b637c81f9142d46ae4998e58a353334488a865d1985469e6b087551aa546961dd86eca34713ec0a486f0a343055c0a98c9ea33f23fc8cd8900a1771bc449289312175467638082e503ea3a3a8cdc6f30986043c3784cf98e0207d467c4ed195aa296c76851999a6e42fa8cbd0df15b146563368640a3273cd48c8cf391c71463e33690d898ef31a463b8ef8a31b24e40a3893a98f3243c6e5891721cd31ae6358c791df1462e438886f082a104c3865189a2ae3ac27dbc6ff049a3eda6c6ce051b19461e37b82bd1d2546168318ef0a307376c7085181a19639e673c86eca2c724644969162a2ff418c6b0517da17e27da8bdc6f90c1a0e3470a517985ca093467c87351e1145de25c84bb193945d669d814d212545ce66580631dc130fe61f87831de537e66188df8a2e3038c0728d56a2df1bec11f82251b0945b62178e169fd31bc42a28fe8a2d71c041298ecaa2d334d44a189569da343dc55f4ba59df62e947684d359ea634d2667cf53199d38e67a98e389a6f3d4c69b4f5b9ea63d6a662cf5319893cc67a98f3099cb3d4c67250db8882334421e90db0ddd459e375860d069a3bba80ac2bd1bc93d964ef89f922b23d7c5108f65146a3da452490fb14be3ddc8819015218545664fc908ca06f251c72c8e63206d3e9e6d48f9b193d3c9679286fe97333c247868b991f4d456e8ad878722b1459647584b511d9458e6e58942a2c32adc55f515fa2ae0a9c31b50f1982e43c423d4c278bea309c2f5515d85c632ea8adc5d30ba218da8acc5d30ba218e28abc2ab0d0e1bd281ccf5315961bf47a1894312ae34d44ef89f31412287c5188a4514b643dc79b8ad91efa3cfc79c8e391e6a34b46988f3315822b5481c51558a8a110c27a503995da3d246cd8cb92072370c7368f471b3a2b9a82cc9ff1402337c82c51539e1e3bf47d68e4d1d25454623e914f8eae11ea8a6c5270a5e1c3286ed0dd0df1452e6588ca0a2931bf483e82b5176f2edc75d5147856a0a028a2cd5522420e5c6b250dda1ba350a891c6f90be2448a83ed07d0df9450e37b8d3b1b6545060a1813d0e1544fe4ff8c63140144f637e82c11add36de3758db70ea63f027a9c9652226258a7bacf751ea644ec4714f539ea623e289dc8eb11da236c39888d8a03307d480c5139886615ac89bc637226b1e1c31c5133881610446504bc1823e2f040905131873e2e4a897c39f20e944b60ce8edc9ba712dc25e86f10e020be40fa8dd29adf1bf417c8d6ea2571c0469e8ff8a03f094c80f4f138c761dfc31f4d7d9afa)))) (q (q (ReplayFast.packedGroup 6 0x27dc50691cb1492297c8818af3247d4b1e37e8d5f22e24b1a957c6fb178e09849574dbf8df636fc10081ff257136fe15e86fb257a217c68e8f511eea2324714891d217624943788dcb21023d5c4a792171eb604349658a2723ba3e7c115915d1cc228f45338b1f1fb6373472a8d5f1b624a0c6ad82f71e3e08fc37e8acb20de021496b90d90ce236fc31c87850b7a16fc21a8429193a3f246f98bc302fa335c21984350de2301c6018e87185239fc6ec8d63183632ac23b8ddb2226428c8478ccb011a327c84a8e1499af335c6b18cad072a4b3c5d492cd2286424c8ba80c725b136fe81f906f0de23f6c6df8639195641d421a8433085237641cd8df3195205f464e8fc91bb6335c60183531cfe306c23b91132146423c0468c59212a327a96cc0f91d694b5e6ce8ab71fb61e1c5798e9f22be070c21989d7241331e490450958b3a35b40b09094a2db358c8b68c36a5ab312462a8efea4ef292490b9276a5a731e44648e28a40f38a448d90bb18f2481a968c2bd096e1a9c2198fb921a218e267dd133212d2ee65dc8cfb023d4b3e7d68e86a59b433466352cb8412081474752c98a5245dc77352c78de20be437882bd019e3a9c5ea8bcb05013eae8cd810d1f563f42962cbcb17a237d2873c91721ce47c28aec2a922b938a67a092131c524722961c4290c714b0607c8ea8a57f14f466c52bd8d123a7a959c13f25654aee7038de2a5730af485792b51bc53a9e37880cf1d4e35d40208ddaa56f2fe45fe842f21e218da95ac0e319354ace05e8d869f3f010c7cf52b1849a3a7a957cfdd1ab136fe8908d631b7d4ab64a18d36a4af1bc43599256a4ef42fc93b4eef8dea173c2e382271ddd4aae375834907fe3baa691d1811a45393672686fea2f71e148bd52a9941a471a953c8490dd61bb442f91ed214a4a968c88e6324c5348e7a0921298c3318469152a3a0b232b489f529fa53e437290dc6f713d6399490d52a19aaa12ac720529f8aca404269cd04b1956458265dc2ed1975362e1c98d8a9a5f34bc69c529d93aa496294dd19b1e15456e7018f08a0071bc429d84b72005308e3538c231cce13648ad5299963e3c24173923ea1cb043487252978d4e475a913cf3b244e3cba8ebc38b23ad4a566198ed71bed42e65fa90b8a527296c68552358dde14fc91a5291a23227da915d22b227d400e378843709ee400a6fccdf91dfd338e377853b08de0d5c6714eaf9f9e3aba947c7611b154a366ad8daaa4730e2491c528b93d61bdc4f0926713e627547329210a51327cc8c889e0a50f045c6af5285896e402c26d52839c063a3a66accd51a4d4a0637984b70a763a02801cd8b0ec2400a899c871226621ba93fc4a5094e1c32744c6ed0dde3d94744527d9ff21d246d5527b8a56431293ccd1d1e8949de4fb9275941a472a939cd571ab936ae0fa8daaa487299c7328d37217e27dc50691cb1ed643ec7bb90c315d62b6486f91032486297a84fc9f7141a471c7b4909ea4e321c47ea886ea3b70bc48ed526f963e49747b590fb1eee430c5758ad921be440c52f8a3d1491427e4f991cb2422292484f526d956e3caa935c9d524cd486648789171e864862934ca4b14bd499e71b91cd24cb27ac79a4ecb84920b9c7655263921e3cb48c891c1218149861748eca9dc71d74771525f8bea17aa691cc0721e545d68ba814b21253a2e1df8e8aa36724e449d8e2b23653b467688ae6999f23ac66788ec9e230d54788506783fe419a8dfd06f233646fa7adcf5b1a4533166628d229ebb3d6c7ae4f67998a3d72697ccb91a5d335665c8cd4a38f471c7b3525da38e28da8e5d1c714693dd67ba91ca9a6f257469b51c991ee472292cd2590de135468ab8d509eab3d54379525b9e3e183c7784e39a3363b9a6e0d1131b81494e92986fa99e733cc37d5019a0321bea8e8d1d10dd5394672886f2a3bb477438051b18d0e46c280fd01f0dfd405680a86fea25344a43764fa396e23e8a874cf250c493ba677486f29fef3fdc37c51a7a34e1baa61fcc3f0df937a625f8621088237a267dc43519f5340e7d68d029a0f4334683522da45a43a28b1d16321d13ce679c8e38984708a46114d9f8de213041ce853b1b3d496649290bb22c6481e4ad89571a6e481a92bc4411cad49560e88e54a44b21c443792252049494e0fa82291b6147fe63c91fe9caf1bc41cf8e56a4a30b9c7475083956e367486f8f7715b2420a927c19b1db9493629e90749d33184474c50c1a18238e2925c6eb205a37fc2868f18a4930fac2a083e51c823592841cd9d15d62c7c84151cf9ab6473a916d22d22c5491e87b8a5b1a6b28f452252319aaa358c9188ca0a1731bb45fb90b899e707d46794f2f9e5e34d287fc2e721fe3a3a922c5771bfd490e51e8a489dcb0e54772502d8dda37fc8168e00a483292487d8a5f220648fe56586fd156e3674809523da03a2ea291dd0ff1e1148e62fa8ee2a46f37ec7a14f399e7a372c79c511b83ea446a91ac3571af148ce1cd8dc4a46315dc2b48ef4a45f1bc4359839f0a8a110c84351cd94164732774c3bb0a7a3ba2916d22712853a261aa8e88a41f21c4437920f20493d565cd8f549f6b3ed47eb8ca0a45732bc82c5229a0e6469a913ce631249487e90f8e38a44b32c48994fbd9f7a385a911c939127605240a38d3aa4433cdc56c4eef9d863c9c777521fa3fa) (q (ReplayFast.packedGroup 6 0x4b2c9418a3d05c6289c7308d5b221e3bc442f8f1f25ae1e1c337866d0c7241046ff84291f0a351a96bc92523023d447ba90811eae1bc46ce82bd257a2adc7ed863721b210cc4878af31236253c49888c9128e38a484b92171eb64b5c94e4f8586863c62887d2bd23a21bac7ed90631f82358c31b842f19423a7c65881c1221e3e1411e82af17c941e66df8e071bc52f2e6e682bd257a444437583bb0a5a47447ed8fcb05f24454378853d073e36fc9658e8f25060b8c7668bcb20f23c7c77881c11d3d41e61cf853d0dd60eec15e8ba9259e43346d981bd1d3d2f2e95e86eb1fb61bd48b3860d069a0e2474e8ca1196241dc8878f1f1f0a3bc411e82af17ca3a7a6dfd19b1d01444637d9111049a36fc10081ff25712f0e1208d849b7f4444173824d1b9a39547848e8f1ab63c7c378919b0a7a0e7c6238f01175236fc92b85770af22f0a6dfc2bd049a39543788f1f073e2ea48668e5719a23adc1328e9ea2231bec88886fd04a636fc10081ff257139ce37d81ff1aae3f740218ec11e4e39ca5e8cc151d0611e2739c6fb1b0a39cc1178e9d055a43b46f54dbfa2221bf412986fb1b7e0e7c29e82bd1b9a39546ad8f1f175243345e8822b1b6241bc9678cc7037a3a7a5e8d1110dfa094c6e68d5b1b7e0e7c72a8f1f17520be415e92bd0a7a3f6c5e889d50dea1bec72a885f1a3a3d447ba908122221bf41298dcd1ab636fc1cf8f1f1752433417c8923047e0bd415e92bd159a14f455b8e61147a299c58f8fdb1796466c72b8c471a9a253c6688eb717aa4abc2148c41087a18f431c88db05123e6c35385cd0b8a238c812890f144e246c7ac89311ece41e4837902b1b62212c11791b51a5246cc79f91c9128e46448b1921723e242fc4ef915913f2499c8e58f5f146229246eb8a451ede297c52d90fb220643dc86f8abf15b22b547be8aed1e9e33547a68e3b15d23cac7998d3124ca0d2c6965265a37a337c9324bcb8b7a1bd488886fd04a637346ad8dbf073e395478f8ba905f20af495e8fdb25963a3c94182e31a0e2f2c1e18b9b21e6310472b4bcb873e2ea486682bd257a14f49678bcb198e443c7c282af17b63a7a5e8c5e9259a466c25f92831f023554766c42f25aa18da7c0c6f50696403483a8e6918b62e6a966c5e90dea1bec5c98c4720de35546d8834b201a08c474e4d2da01a3a72932d2651a5941e683a8c2b20f14abe2de86f5073e14f46a38b9b068a4afc9678c2b180e331c6318e689b1f18e486c842918da2f0e5cd90751785341e2de839f0a7a38fc86c90e3085231b46a38b9b20ea4afc7468d0706ae363c2c08eff1f263412888cdbf0df60af48888f9f255e4b3410081ff25714b3637d822b0d660e7c29e8e551b623c7c8378ba9259e4b340de8e9ea22336fc37d89eb0d6637a41cf853d1cc2299c58f8fdb057a1bd44ea868522223e046df91110df608040ff92b89f03373472a8f1f048208fc5d4885f0aee15e45cd9075257e3a349678bcb259a3e346a38345180e0d5c7348e9b11b6171430685c72272212c513910f032a253c7c08ecd1a3a3d447ba9081121e246c7ac8f6711c643b455b8a3d1fb60b841718fd524e246d469491c9122e48644998e591a6e47c485f89df13ee45647af91cb1bae29247b48a5f21f6440c5e8864d1ac64b041814bd1a1b2195c5e84ecd9e123a3c8cd8c471e022f0e6158ca097a32bcc91f52c1995a4b027c6c39f20ea1acc81f8c371ac610bc31b8e0325063c248cd8b9297b72f6c156516d8d6637a41cf853d1ace2e6c8b651118dea1a1437d86b31bd20e7c29e8fdb1e4a2f1c1308fdd24a644440cc8f8d1fe639546d88f1f04622ea42bc8b9b257e45b46a383451773301c74d516d873e41d4359903f22d93fce1308f250d0a1bec3598de9073e14f416982cd1c0a45c46ab8ff32272438c5dc8d851e3e359c8a28b9b20e92f2e5e58bd1198d3fce65186b3073e1a9c5dc8d851e3e35946b385d3193a2e6c8798ff29b7f2adc37d8e61147a299c58f86f1124a372c4a78dbf13aa2f0c5e3825304c21bf45658fdd1b3a494c51388c91a563dd48408f571ece3b34353890f123624c442f89471a3a485c71490bf18f247c457991ac9d9b289c6ce86f50d0a27544a78ab71cc2299c89c885f1a3a4b1a70ac7850dea1a1431c90d91c2a10a46658d4719460d1464d8e9b1d3a3b346038dd91d0a304c6178d629f9b16f437a86850c7243642148d4717360d1474d8e9d180e3f325dcc0431d82023c0488bb8a58f372c7a88f75121e246c4988947242e42fc8408f571ece2bcc8d691f118f223247144bc39b7e1bd434286f1021a1bec15e92cb17861bec963820103fe4ae25e1c6fd227a392c8b58d5f17860b8c8b89111053e3e145ec82af05592e860308ba0a58f3674378810d2596289c6df86f50d0a27544a78dcb124a2adc7308a3d14ce2c7c6af9283159644e442f890f1a3a347c7a88f571eea3d9c48d8931128e485c85f92d395e646b496991f0a5832f4487681ed1bb61c2c7d88c9f02b64b026dfc6f1021a1bec7cf92af1b7e333429f92c70df63e7c9578cd7040207fc95c4cd790be34747a88f750df63e7c95788c91c52247485d89250de2372c8408f57129e485c7ad810d2596289c15e92bd1cca2adc7308a3d14ce2c7c7ed8d5f25062b2c96b8639086631e48f891191ec2375c7b490fb13d6) (ReplayFast.packedGroup 6 0x38c91e86eb109214b41dd90a520f247447408f851ff243cc4878a2706863c6462583fd21324b3c4eb8e59073e2b2c56682730cae48c45d481e51be9396648b8f671266396490b90bf235a47c490c885f212d300e1cf853d233223247028dcd1ab616fc2de82bd257a4aec58f911110be300c37588490a5a0eec852909720f24a0c7fc8a2725a21bac95e856b0c1a43648718dc91bfe31b45d48f1f1de2071474f52d193ae4b442b485c90b8635847e08dff085e43c2968d1811ea23dd44648e29123a24644998e5921023d647ae86eb077614b48e8853d1cca398455b92d121b218e48719219085234dc64e90bf06863d8478c90211bae0ff43369099159a27ac5799242a59f07140df8ef11e3e2ea49678d2ca47b39546ac8f1f247a3f72878d0f10c7d300e1cf8dcd1ab608ac72a8db11e3e02145d4901d257146667028dcd1cc228f455b91811ea23dd48408b1f14ce0af437a89d5233214f415e8c03119234ac7ba9081129e2bcc37a856b13aa38146e68e61147a4af455b92bb163e299c42f8d1d1c5224747ac8f671fea0e7c29e82bd1bc6038c85786f50ad6356c2de92bd1c0a444472a8f1f1752433480e92b524163f749418e311b6204c41188ecd188243cc28c834519b6318474d4ff58dd6212429683bb214a18347fa834d19ae425c83c8f1918963fc46db8c611d3a246490c8ff92122318c89f906113d624cc72c8d3723e2289c6fa8f63217e277c8d6909f04e62b2a8ccc56b0de224946e58f0905f23d5c4a782e90dfa2b2c7b388c9144e36748d98e2925a6247485d919898830e7c29e8f011cae31049574c038dea38146e68b1f18060e7c29e86f50ad638146e68d5b0b7a0af495e91111a9a466c87985191d1e4a0c1a282e105c638fc86c90e3086a3a1c37a8f1f24b639546e48c7307d2492a743cba920ea3a1c74692cf219a40746368c611b66447c6ff8ca11d3639a40f381ed03d243b412086eb195a183c64f91bd0e1636c40a580f91d6a3f726a6c39f0a7a1bd42b58d5b0b7e16f415e92bd1c0a4aec8888cd70dd6395478f8ba9219a40746a691871bd22e6c64e92af19b6328c1a284f5180e482c734864b1d364a0c7ef4d4d9ab60e7c70282bd2576335c3758e551e3e2ea4866853d0dfa44f46a68c471c0a444437e8fa3073e14f437a856b0b7a0af495e8e551e3e2ea46c7928302264ae2601c6f1124a3c2417c82e91fd61bf45658a2713aa372c4878d1f1eae217c68e8f511eea246c49889471eba36747308a3d156e299c4a79217217e4b4a810c6eb0a5a408275ac0c51d69335e29e852d07763a0289cc68522712f666ed8ba1193d44468888700982704ac0948d86a58303ec64f4e2f82c238ba5edc28b05121c2a696d0cd1b65419687b91f914b5448637a852d0c1a0d3491c91211d3a11dc625875f20ca3862890c6f50c1a0d3474e84771896307c8905265885e18dc629847e9efb1c2c8a0815b024532f617f81631979499e5dd811ca2bf359c5cd4b939e3e2e4a89ad13522bd46ce95e86a7086644da5f2cef11e3e3592827c6fd159a3694827529da2ae3a7a771cddd1aaa3b8a7c2c4b70a7a3ee2672cd4719c9491625b910f8a7a3a0295ac0e5256938760aa8151193d418e84b8f5d25af253c92c51db84a6476a5e5c8c91c5138ce5798f4899fb37a47458c9c98370d1c78c8c1b2165444688886ec9e073bfc781877b0de12e9e5d38ae09a030bcc6214e3182263682888c2bd22221bac7188dcf0df62f1412682012571373e173824d077614b4962cf091d1e1bc429e90789c6338c437d4f9586863eea718ce31040a38145e291110dd60eec29691d11fb60af4100917121a23e5415e8e3122e2434410082051c0a2f149628e3122e235ea962c6fd25723c945df916d00863c7c9624f958de2043495c8f2504a60b3c5df86fd00863aac78f92c49d57461c6aa80430de235946ec83951d563284918813f028232c47ca8c9f170a08646e75187885e19bc31e52c5a58a461c6808cfd1c6606a2718ce31124a444442491811ea23dd484086f11b963d5c5e582530dfa36745e3885f15963c945338ab70dd6429415e8e6125ae1a1437a89d715e639944a788c91ece38a484b891d2176458c90b91f1217e277c7b09159238e486c93752d78dfa1bac1dd852d23a23f6c96b86fd23a21bac7ed8f1f20c54b5e96b85390a8238743758db70bea0e5430886071aca36f42e290d89c3b358c86c863d1fa610bc6ad8ca12462410483b85cb0b8a387296bc6eb077614b48e88ffb1ac6436431e8fd3085210bc6ad90411a8e172c2e283431b2938c6888884923023d447ba90811fb61bac1dd853d17963c94968890f12363d6412986fd1b3a2f1c42f8acb14ce2adc85282bd1cc227ac71886850dea275c5798e65129e23247b38e29212e3d8c48b92191266396469b91f1217e277c8ac921b238e49ba718c6fd0dd60eec29691d11fb638c4359839f0a7a0eec83691291752358c2bb863d085e37fa718cf1f20c74b14778820720c633f47e081951ac638c431e8d01085e37d46508f9524612f2e53391110dd60eec29691d1214a212458f8fdb057a4af46e68bcb0dfa2b2c96b8bcb0dfa373415e92bd22221bac1dd852d23a23f6c29e86b720f24b2c747928305c6443c7788f1f20da358c1cf863722522ea42179244a5af1bc46e5810d1e12))) (q (q (ReplayFast.packedGroup 6 0x470e37591c30d4e0e347208eda9c63453423e4ffd9ffa1bd28e7cdcd239e38c26bfd20b24a131d663a86eca1fb1bd430690fd0de9429e35990a69837455c74f4c7598ea3c9412682530dfa306c6bf884923023d447ba90810dd614b41dd91d1214a398451e8d9d156e2b2c1308b1f14ce0af48218e0503ea45c416982cf1aae289c8688ca319fa1bc44928dcb1eae2bcc4648e29123a42ec83183fd1b6a1e0463f8eab19123082831cf19069a275c42f9062a08731d4792824d04a61bf460d8d7f1cca21248c08f511eea4204375852d077647448528e61147a367455b8acb163e299c42f8bcb123a3d648218ec11a8a299c58f8a3d0dfa35fc42f8ec10dd614b41dd91d1057a1acc6f48db91f62358c71a842f0876385c7798ef70d061a048688c870af2381c35e8c9d0d820d0c7c8847d09361a426a2c92521762bcc464909722c634dc7ad8d451fa61a144eb90bf129e3d848f889df22b2471c90d926ea0871bf46bf86eb0a5a0eec8e886f10a7a1acc6f4839f1b2a3ec46dc8d631c6a10bc21d8c471dee3bfc28b857918a232741a1847c9843010c15e83fd184236d470b8781085e3aac9188f1f03ca37aa67ec6b319fa158c2bc9187208535162fa83951a8a2f927e9cd631b6a385c7e9842f1ab638d2760c84923023d447ba90810dd642945e5891d1eb20eec2968e610dfa367455b8acb222236546f4892521762bcc464909722c634dc7ad92c322ae1a144eb8eef144e4b5a961cd9508521bac29683bb23a24b0c70b85c51b6e358a71acd551c6a32826cac6eb0a5a0eec8e88d4706863c641fe8d631b8e43642e485c31b29371e2e585c51b2935fe375852d0776474437a86850ad618341a69167230e36dc6e48e9d204235fc6da84010806371c2d9869718fe172c3868c851879306e63a826104be3f7470a8c7504be09847ee9253144e398451e824d04a61bf46ce8ab715963c9458f8a67057a1bd44ea86850ad62bcc60d8e0522e20b4c1678d571d62010c7608f27119234ac7ba90811fe61bc44928dcb1eae253c7b392071f06385c31c8d8308e631fc5c384b3096a3aac6448e72983731d45798f25049a1bd434282530dfa275412f82611fba494c5138e61147a367455b8acb163e299c15e91811caa36c47a88f1f04623dd48408c1b1b96253c9638c2322da243c492891b1eae24c47b38947242e42fc8d691f118f2232471451398d4e44e270acf9f1ab139ce30c8dbc9f0734ac7ba90811eae3d9c5338433121e246c4988947242e42fc8d691f118f246047145207924a1bc46958f750a52243c8c092069fe745c4702824d0dea15ac342825f04c23f7412986fd1e4a0af48b68ff31e3e3e0c1578e72a58f043437a856b13aa289c6ce8ab7180224949638fcd0eca3852963ce61147a1a9c9634c018b7a1bd42b586850a7a37a41cf8d47173630045dc92be98371bd4342856b230e1bc429e86b31bd20e7c8b68ba90b7a351c8668c1b18024abc95f8e9b18c23c0263acc751f6e48f463a9199057a2bcc6f1894f258b45c415e92bd156e23246958f7521024604714891d1eb21bac29683bb23a2398451e92bb163e299c8888dcd258a356c70182e92246289c621834d0686275c7b38fb11942426482392b7085e449c2b1847b11b631147a28dfb1c22300c37e8acb19fa4962708c6f121e6395a7d8cd45207e3c7c7784c438dd60eec2968c4b204148f691e81ff04024ae291ecc7522223b766e68d5b045636c40428e55048208fc8ae8f9f057a3a7c6f192b90546038c76e819b247a37641cf86f1021a47748a08c431f6238446b6815b01da3aa405290a1193d31d615e8c7517261bac6e781ff04024ae25c9cc75057a4a748cc92bb05ce2e4c0ff82012571306e28c9257a4ae2e6a5c9c6f51caa37347848e8f1e3e356c378919b1cae14f41cf8c4717264b342f483c10786144c2af8d55193a30ec60b4c75857a1bd494e9199257615ac63a82bd183645c46f14c758dd614b41dd860d069a372474e8de322e2312c9628dff1c060ba463a4c1b8dea15ac55b8e61147a0af494e89d523322c7c53391811caa37347a88f1f1ab63dd48408c1b0dea15ac29e839f175243348f4913d1bd2457c7c651e98dea15ac966919b0a324a0c83a8ecd186d306e37889251b963c2417c8f5705d2253c37e8acb144e3d9c8d98d9d121e246c4988947242e42fc9694c039f464a1c95a5199a332381488882bd1b9e0b9c3758f091d1e395437881131e3e2ffc1cf8ba9203a4ae26dacd630c7e46546da51998b7e1e147308a3d057a4af455b8e0523023d447ba908125762c7c5338dcd1ab646644648e29123a3d6460186f1124a42ec78482f91c060ba437e8acb144e367460d8e0518061bc478482e31b9a0bdc08691dd2332356c88882bd04563e7c72a8db1047e021474f8de325720a8c62180e31dba45047d8815b247a066c6ec91e91c5d306e375852d0776306c9618fbb0f0e2bcc74f8343129e312c8698475242e408463c86311eb615dc77a91f1223246b44eb81c50c1a16647788fc71e3e379c5d45079a13a3272961d195258610bc337863ea5871bac1dd902119420d0c6db8d470b864b0a8f4cd6d01da47a2601ce0523023d447ba908123322324714891d1eb237346ad85bd1cc228f415e92bd156e4aec58f8a67222214f41cf8c0315e63a7c8578de3129e) (ReplayFast.packedGroup 6 0x3e8c7478f0919521bf492b8faa9fcf35dc15e8de49aff093407291711afd463e2b4918e9aef35dc3804edd9bae3da26bbcd771dba1bac7f389eb1b8e1bc46e5884923023d447ba9081124a3d5c7308a3d0a5a399455b8c75057a1bec53392011e4a094c37e8acb0dda217c85291d11796247485d92c31fa6381c23290d115e63ac446d8d4911920aa415191b518f2450469b911b1eb6289c7b18dd71ed243ec841910314be29248e58a0d13ee42fc88c89d71e763fdc8db50839596420c37e4fd39aee3b7451e8dc70de2372c8c08f511eea42044928f570dd63f9c37d8a6724023c9412986fd15961bb442f92c31796247485d8d9d0a5a2adc63a91111fa6455c34286830d02275c5798f5d129e39f490b85390a82492485f8f192202089c58f91c29fa71bec6bb8dc724023c9413082530dfa1bb476e86eb0a5a3f9c8e88a3d0de2372c42491811ea23dd484089251eae299c565885f25863f4c78f911b144e186463a8e99214a2f2c48e90bb13d639847328ab7129e39f490b85390a7e15047ad88db1ec646d448c916323e244644fb8a0d238e3da487d83eb1b7a3c6470b834d239610cc4eb8a49121e297c8818af320713f4e6a48d550de204348208d651ab60e546508fd30ad245c47558d56a58721248c08f511eea1bac8528bcb123a42ec6ce8e610a5a2adc88892c322ae1a1458f8eef13ae2bcc5138f5d1192425c96b52018dda3b746bb86eb057a4af47f392bb2402392c62186fb057a253c57992c51e35392e900853f199a0af437d8dc70de2043437e8e4b1ade0be45e78ea722e23732621c6eb0a5a381496187850b7e1e1c7dd8dcd0686356c78c8c4307ca0fac2b4857720ee3bd2900cedd0dd614b47f382bd257631d473e51419aaa1bc40868f1f047e09048208d652282356c9004dc79dba371c79282530dfa37a43758fe70a5a1bb48e88d951d1644742bc8fc90a7a1bac2968c751cf9447637e86b3214e447471a4dc79dba1bac7f3852d18ea0af495d8dc70ef63b9a6e3c2bd0a5a31d495d8e7c9fcf0eec3764edd9dba1bb270ac68b22994ae65b98b77257138760ee81e31c393b7637d8d771dba097c1308e149dbb0af46bb91111bc645c476e4e159fba3852620d075186d4ae613092b89aef1bb43808d7718821bac29686f50c1a1a142b5834d1d3a0eec7f38c7d1b9231d474c8dc71e4a094c37e8db5230e1a5c8108e350b6631a26e3cc410dd631d46bb82bd2576371c37886eb0df64aec1dd8fab0a5a1bd430686850ad60d3474e8fe71ff249947018d251e1a1bf46ad9120a4cb448c93290dc98d31abc8394dc7877614b463a853d1cf935de37a8c410dd61834296834d0776372463a86850ad63a746bb85c10f0a16f46e387011f9249948108c7318d243647928dcd1ab6410c73e4d079cd63b1a800c0c7193d315662a928f2001310638086fb1882097c1308fdd24a6289c1298acb1e4a341c6ce8e61147a299c37a86850ad6275455b885f1a3a3d447ba908115e6300437889251b96253c7ab8f67163e23247148f83123a42ec31c92170d4e4822600c6ed0df6097c1308fdd1e4a0af460091711fe63ac2600c6ed0df61bd43428e551b623c7c1188c0122d9310637d82bd188245c46f14c419a0e1bd42b589d518821bc44a782bd2366217c68e8925021a36747308a3d156e372c4878f511eea246c4988947242e42fc68f8f591ece299c37d8b1f1ff2357c5138acb25a5310637682bd2576341c37d86f50d0a15ac63a91111bd214f46208d8f0c3e378c5cd91711caa3c7c8658f8d203a30047e6808525713f363078db09b1f1bb429e86fb0dea1a142b59111057a363c8b88de29b1f39549418d8f1e3e18e4865916d086a40747e68f1d0c1e3b326c7c56b0d0a461c376853d073e1acc72a92831e3e4364865916d0c9631746c78efe9d9b3f746d84c41a336310408992b8988332a47aa4d079a0e1bc408686fd04a60af437d8d5f22e2378a683c6fd04a61bec15e8d07021a357c8b88de29a0f444437d86fd04a6419c37a86850ad61bb41cf853d1a0e31046bd92b922e202146e68e55250636c46ad8f1f1cce3b3496691cf1aaa12fc7c04c4182264ae2683c6ed0a7a0e7c68386fd04a61bd4342856b057a38143c285bd1b9a39546ad8f1f0bca4334620919b097e43cc9418b9b1d9a4afc95783571dfe43a46828f930c4d3106376853d073e311c6204d07a2221bec37e825320ce1bd468386fd04a61bec342856b057a349465e916b1c96043431c90d905c63fac6af843522e2080476a8df31fba2e148b78fa717b6056c8474d078de21bb429e839f22221bec37e825320ce1bd4342856b1a0e46fc6bd92b922e2021472a8db125063c7c733863921c6473c6aa84291f0146fe88886fb0dfa094c83381132571341e376853d073e444437d86fd04a6419c7e5868518ea0af470285bd1b9a39546ad8f1f17524334683919b0226482c8df8e571eaa4ad45c28cd118763adc5e88e169a0f1bb434292831d1e0e7c2b58d0717512f465e891bc98eb31d437d51ffa08e459465051c39cc2289c8e191fe99f714a4219847a9a9310bc3378e1698f334747148c7922c610cc6a48cfaa21f443c3764e1d9c3a45d2942c38b250947d68668df4a517484494591f519be45848c84fa38e023e8c6bf4c7598ea1c0267ec49f08f1410e1f583e50bc9)) (q (ReplayFast.packedGroup 6 0xb7a8e6d1cd13d63cd27f7d19123733aac8b291b89fa71be47e9920a9c9f1bfc7278fee9933326464b8c95192212748a68cb2980f0e7c2f24ba3974611e2919d2330dd93d5e15e8d771eae34f437c4bcf97d62f9c3428345179d302e6058c071a9d403e8ab8533201d46f628181450de12f461018e8ea5332bcc37f8701021a2c7c6af923f049a4a628b6c701021a45b412986fe9877094c8b650e393d61bdc7af8f6323be42fa7e9c2331fa546fe37788d91ce23e02847d037242d421e843847697b71a247074b859f5235728c4d1890dfd390e6688e431af149269248d129be70d0c8594ed58dfa067c1418c789fd708a47664cbd85ce09247864f5f9ebe27ac4fb4f93887a3842682c6ff057a378a7a2d1811e893e3688a8f8ca1d3159c3368e28a55f1acc8054f8191c6484a8e7c6fb259b08ac7664f1d929e485a7e6cf2504a63be271ec61f1c794076379853f1bf93976498894699cf275c0df89d499b31bb42a28cd8a35f45948d74dfb9e8a37ea600cdff180139162588e44a3cf35548f38ca098d71bf42bb8c6b18ee339a846c9eb223227dc7af908d1bae472c5248f6f21f63ddc52f910321be2b645758f491b3633547368f4715ce2b5455f90f714b639745224c018a5630027c6ccd1025e395a6c7c6ff056a378a805cca120160e5c27a52d38de214f41cf8c46a3670d34239505b8a7a416a8b6c70105f23742939d2730e01493e0bf924e9fe747143774c3f8dfa42e4247848b1ac630fa660d15719813cbe2178f2e9dcb0e247724be383ba2f8a7e9c6f900c60ba47e952098dee27ac82c8f629f0718647464e298c821dac31e4e5d93be3972868c2bd21a13cee29f90b89def358c77b4f3d9e7a372c79d4fbfa2ae3f8c7df86f49fff3ffc3764e5da43628c28c6d18d1cba42da600c387234d410e7e490dd8d0a10cc84d507f854e41fa890c34d08e93b961fe85f51dc9499688a8f0c98d32fec5fb8bfd0d6638d2810c5c124a1441688286fea2531bb478f839f22514aee23286ef057a4aea835c52920d53bb67038de29c3310cc5e74be3830a3a8a5d1c77508e548ae518922b24212dde05d8b7724160b9c5d14c7398e62f8c666816698e733340b24c5398a63a746398e189fe31bac7f88533071a1d8c77652b18dfe0a9c95851358d1244d2773c34d20d544763778355093e353a6cac10d1b0d46be82391af20993bd66c28f1f219541de378843d0a76402c9474ea79cee32ac68950c384c2355a756c1f51dd537666ec839f1d593b167628c9e9f5728c45258f6f21f63ddc7d590c2978f2f1c77d4bcf9f9211d26b7c53b1bf94b1688a86b31afa1bc2621cd770dfd392e37f82571bc53b0e8b88df0985b0e048d34d539e4e354a928d2510e01445688a86b50df930e661c8c2d1dfd3b6e76d8fdb1d854b5e5fd8bf922661bb2819cdcb20661bc27eccc9d06ae3f62777cf75119234aa782c6ef09460412794ce0701d14a6694c8700a00340043775227a44e486294fc6f90c1a4a7a771cee30df1326e64d86ea9a3334647944fa39a323e8a945d28b0ded43fe87f870098ab1c040fa8f0a9893312462a52b9a5721bfa8edd1db0e014afe95f86eca4f749ec3795287a50e1c026d5cdab0e0149f693e8700a47348e437c51d7a3ae1be294bd2970df1446e88d86faa4c349843804dd18e02374478550eba1d61bc273ece7d0de54a3e378928f1e0931d678f8c749d973b2c380506784b6419a745c5bf1d1541c62df90709a27344c5284eab96fa2de4826503997062dfc82651639d2a2e347494e999ac632842bb8ef8a387466c7018e8e9a17342c52d8a5d1cc228a469851018a5a48027e9cfd30df1356e8cd8d5b1e1549266578e76a36f1a5c34e870c9c7f15ac71f5083a0ea3282964c6f31f924b228a0c70124163fe263cc6fd1d761cb475b51b597f63a12689ca5321de344a916c6fb04823bc26fdc84b0dd6217c3768dfb212e23ac4769047245a4892742c6ed1bfe32841ca8e849c171bb41ab83c31c153f4e0c08efaa25b05fc89652c381fe330273dcfad1d2540065c38e450082400273ece7d0ef239ea64dcfdd1d92326a858c52d08ca42c2900c465224d460e8c186f09a030bdc6804f578dfe038c1308f1a9b8f1bfc153824d1f6544268848c9a9f572bac56c90df220634d45304f078dfe455c7594eeb9c063c2278ccf191aa63bac66590851df52ede5db8f06a3eb17a48fa85e6a4af356c7854da38dfa368c64f4fa39e5247c26bfd0ab20993f9e0ad814f0245421e63e90549d7f3afc6688b870de214f48435037922e42ec4999036a45b128c07d86ee99eb183c67a4f29a3023d44471921312323ca49169218a383095c12a8fdca0af119482b4f2f869a1a1423f52c18e020b9c1248e8ea29f11c46f150278856409a913cf2d244d430649290c09c63369c2328e31229a453a718c4651b4e38c2842c2312109413647588ed1ce21bbc82692c09d9b3b3437d5219a3023d4447192131e8a37ec90c890f1e5a3cbc8e08f3aa4db3c7c7fd504fa09e49b45744bcd869642ca68dcd1b2449406e623901a9b47368c0cf8eba9ddb1bac306834d1dd935de6bb8700a2234acc5ec4cbb854a057465d4d779aee40546bb824d0df645c4888919b05ce3a3a6f5cdeb179a3a4a63ad0cd1d2544463768d77222231d437d8fe705ce093407291711afe) (ReplayFast.packedGroup 6 0x3a6c90b917d24ea29247b790fb247e440c52f8fab14a1423637c86f105d23c228d1d203246d3eae6e58a29163e2bcc4928e9b242e42fc6eb917d24ea29247d58f6f242243ec4f9929913be440c8b48a5f125a294c87792030422413278dc70114ce1bd472386fd1b3a2b2c37d8fb7156e1bfc57989d7147a123446d908110be45647cf92071eb2333429588c908661bdc95c8d77057a434437c8a291e363ac4606822703ea097c154922d1d9a1bb44a78849214a14f47b38f410de2249474d8ff7125a468c8468a5114a6492410986ef0dee0af45bc8b7d172a400411f8e74a0f33f2483c4c0d9822303423951e5a3ca3cca8d1d1a31a3149669639258979f10cc3b285390a8214ac3428bcf1b9230b430a860925923eec6de85610c79468e8d191689f5728a47d54eeb8dfe3bac7f18fb29c8f1bfc1298e46a42710cc9094f479cda2bcc7a34efb8df2061c1728efa9cb31bbc24f8e5ea43f1bc44928dcb243d337666e8abea2230b9c88851cba4ea422c8e550e79b96439a967c68b1df93e164968de79b9645a27e3c2f505e21c2a90dd21b24d52f36342912720aa2f346504ed58dfa0ad476a4bd9a23a38d2863c063218d2dfe5c08b7f16f2444c294852d17b21baa616c52b185946368c6890f206d39ce4ef8e729c5f0b94784515fa33649f25d1d05519420d2c5d14fa19f421be282bc52920ad44f68428d849803300437551e9a322468c79c526793c238da75ec6fd1d7a1d2475b4be397c61bd2897c53d225d2ef65de92669c031bb41dd8e0098c331843794dcf95c219ec571513fa27e1bd473286f6a0b3416437b4b939806471a864c08521913f1637a8c9f1a7608ac7e250a19ce249e48fe4d6da35e47f292cd1cb180727ac4f9513b8dde14fc2328e129d933b2437a52138d0a44828c0d1812426472489d8f44988b3e6c66e4f99896e3e628e9cca11ac6474a7e2c03b1f894ade91b916923e246666e58c2299bb43dc7538a5a9f4308a47d04f9f91923472914d2290dd537564648f3e98f31bf415a8c78a4bf0e5492f4dd18df21a9c7705029a0521bea630c52d1bf94a866bb86fea4ff17cc93f92a0a46b1bbc23792349c331a1470c50298dfe1c0432c86530c3e3c9437990290de20be46308fbb1f921bb491a8ec31b993186630839b0dd940a6630839f0dd9318679286530caa195c63090290dda1c0437882f90dfe1bec77686210c3e1bcc5cd8dd11d8637326e8c6f30dda1c0417c86ef0a7e33bc744810d1ba140a68148dd50dd940a637986f70e021bec37f8c611e4a3bb432b86590caa194c37690291aee3e7c37c502999de40a46718fbb19ba0be40868dd09bab14f43794dd18e02374478586f90406375291ed21721c539be73790549d372f9485d4f3585f2043479a4f9fa4fa49848cd8e569dcf14cc7734dfb9e8a47f270cc3451c31318637f82b50ded3b3e8de8ece9847248c8fe516d8bde39046f784af1d9d3fde37889251b9624b49564d1d9a3a484c8e4913b24f12ee65dc913b11b2236c7fb894f0e02217c8ac8f431eb2331490b91ab231a1bec376822b1f22275c464852908ca347482b92131ebe12dc940927b20de45b4611884b1b621bf47028f4118d244ca5dcc85f22b2238c5dc8c6123912ee638086f70dda253c42f91591ebe14f425b8bb91fee3d0c7ac8cc5242e46ac37d8529119249e49018e711bf63a0437f92b91f3e4aec74d8d5898c3232493c4e9b810a2efa5dccff7129e217c8ac8f431eb2331490b91ab0dde46b47389203119249e28d6d159237d3fde42f915917ca3fdc46d885f22b2348c5f24ff791c647244649278a2f745ec37c4d23919239c4691516d8dee45b462186f8a2f715ac353917b1fed423e68f908ea4df3d0c5f28f59231a49ba611ccf30df13d7e7a18be51eb242ec9374c3f891a30fa8e5ca0f23954976507925ca38f283c8e35119a2323d7a963d11913f142fe85f8f5e9ce742fc4fc4d37928a34da8f8c94523e13bbe777891aa40f3bbc48e50819dde42027bacf7512352f967ba891c9e873dd48405097a12e3d0a79fd0971e7d3d0684b8918a30346047a04f51a3023d4268ecd1d1e813cf68ab8e4d1d3d2f2e3428bca9a33346479e4ec59d8a1bda5c2cb850e01301e78f8c069fd73fac37d51bba3761bca83bc4b920ed3f665cd8fd8a44f34649134e438196390a65eccbd0e013a9675286f497872f0c37d4f9d873213047ce4b7796de2dda624cc490de13ec62f885751bd93d861a585a50b463b8a5e5c4331ac615ac35386429bf7236c77786ed10be0eec68e8dfb17963d8270cc5291c3137ee8c08dfaa11f3d648474f619ec23ec4937d2171989423e8478cc4a2b334747a84f61923a24648d54f91929e3d9c7778fb11796217c68e4ef38de224946e58e5ca31b1bc44918e631cb9468e8d18eab22ca46328aac39f0d6645527d8d081123a3d626dcc6fb19b6361276ac6fd048e3b52952cf2d254935168598c0d1a9d4ace08692b299a718d46694c998a6e3262760cf1f21831bec1158d84a54b4a948604c2197f22fcc8a24c7f977a361a831c2e90ac61be2926c6ed173649326c0c5bd1b01337e5e186fa99a7334c23a4e3d8d4e38f261dcc3b0e0145d637683570a7e3ffa659cf251e354536375834d18f935d670384651ae932567038eb0a52b313c94a4f899f1203aa79ac2e904a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6a86fd0df1ef143de86f8adaa393292c5304f6d94923db27acca4914c13d0e7a18f58a10342047ac4d1f9a3e3d627bfcb1f1efd3d3e58f8f4e9e9b2c7c7a64f539ea63bbc69588e31e8a472448b91ab242e45f493a8a4914be440c86f8ad9125a45a44ef89f3242228c45228a5b21ee2afc56a8aed1c7639b48408f591eba42fc6eb8f6921f63dec6cd8d2719722d22942cbf325094b3696686faa11b423437d527f8bde49fa864cb73219144d615391349adf35bc3794d8b9b161bc2863d0c70df138665f38e18992f325c64885b709fe37bc631507f848e41fa761cec30dfd3ab60f98fae9f333e6437950979e82425a7abcf570ded3d068c08f409df7452c7d14f358cba197c61e4e699cd21bfa717cdd71ed539a67348d770ded39a638086fb0df239a412f8261211939a67348d770ded39a673486fb0df238bc3808f350df61be41148efb08661a147348ead03ea44dc7ed90c69e6b1be437d8e690e021bf40fa8f349df73bec6bb86f6a4a715a433e86369df71c0437d86f5086639a437c8ead1df607d4929822b1f7244dc7ed90c69df71be40fa822b00c63bea929d1571f653ee637d8e690df207d479a86fc9cd339a437886ed0a7a1bec37b8fb924a6363c3804e698df235dc37b4d8f845207d480c8ef120de336a7dcc7010a7a12dc1298fb91b1d307660e8c151cd14a165fd9284a30701a48c14dcfa2ca3ce2717c70103ea38ba929d06d24a52e9e5d38dcf19d6417a6b6cd6d23213ede5708ae3208a0a3c9124e379c6e3edc6ba51958d4e46546b18fbca297411c8b2914a97df1bac1dd8bf917dd300e601925c970f2e9c6e7870c9ca73c9c7294c3f927646f449c4d0597062e0482c4fd797e62fd489f4b7b97f62ff489f4b7996f22dec82c52538e02494c08686ed0dfe494c8cd86eb0de214f437d86f7057a4ae47dc8de304be42346bb86f89f7335dc7dc8fd70df138de46491809bcb378c8c48de51e4a43a28a5d14b209949ae4ea926b1c6e49727e9c6f9022234f47e9519d86ae339282fcae115c62e9c84c867b20bd362e27c8d8aa027440c58f9012a25f44bc3765277a4ee297a929c6ff24a635dc37b52538df61bac37c9253010a021c5df8ff89faf41bc929506d8dee1bfc6bb906ca427381c9094faba39a28c2836c7010dee41b41df838109761bec37c8fab0dfa333429581f51fae1bec37c81f50dee41b41df838109763eac37e8ccd0a564674376839b1a0a1be437d906d09761bdc0fa83bf1f5633342958fad17f210c41748f091e4a30fc37f8fb9057a46245c384b12365341637f8fb9057a34148c4917f1e4a43a47fd90829faf1bc47eb839d0dda1bfc5f68fb9057a34148c4917f1e4a3a348748dfea33b12ec6668bec9faf1bc43598fd6a0db1c0483686f714ce1bec51486f91f56467457992b919524234424885f1f3e3d447a18be51eb212dc85d86ed214a217c58f892513d61bdc7d586fd0a562324821868508663bac7a085610c3e43a46068f5b21c624b48c3894f1bae42da654cca9208542de55b8a3d216e39dc8b48f692522472c920519d8dfa41b437c86fb0dee46747928fab199a1bfc8d28fb9057a098412f908d231243a475886ed180241b437b919d0dfe469415e8ccd1f723c948c48fab0dfa19bc7148561208530066008ca106923044807519d999a1bfc8d282bd1f72378a836c70120da093437f506d8dee1bec37c906d23364672836cccd17d92fbe5fd8c0097db46947dc90149f573eac37c8c430ded3e164928f850de13ede4648f409dd7217c68e86ed214a3fde8ac8e9b11923d047fb517f9e3e0fa47788e5522fd3eae38086f50a563eac25d83bf199a1bec0fa82271dd63bc478f8e810dda3edc5f6839917de493437e906d1ac63ee45f38e8b0d66122437f86f71a060af41af918919663e3c714910d18e2319c2f24eeb8e023eac1df8ccd09761bd437d86f1044e1bf429581f51f6e1bb4778894f1d0241c41cd8f1f091241d47fd88db1ac63bac79282e91e113bae37f86f510be3e7c37690a50de23bac130825f239e2124694885f22b23d7c37e8d9d14ce28f47b74fab8e021bec7d586fd0dee1bd47db852b096e07d437f8d3f20de33341138ef11e3e3a046028fbb091241b47dc86ed1f5a310c15e91291d62462460783e30d6610cc7e4923f1d7d3eae7d58700a1b31a9c2b190d89f571bec37f86f503ea34fc1138ef1129e1bf47db8d9d10be456437690a520de1bc45338ccd0dee310c95c82bd24da28f446484331a3a3d7c7d584b91ede41e46908feb10913eae21986ff057a310c666852b1f5a3ee480e8e8121a23ac45c38fc91966303491fc6f51ac63f8c31e8e031fb615745d28ca1195e12c469d900f1e4e3a8a5e7cd631f7d49ce380825324e541e6654825f257a41e26bac92d1bcd3c6e5149274997f484492e4ccd8dee1bfc37d8ccd1f5a123415e86ed0a7a1bc465f83e70e023c6c2958d770df207d48bc92130a2a3bb46ba825f0dfa2f3c1148ecca11b3f74929523b8e020b9491d4f57a522472a92cc9df24b13e169018f849e371c0437b86ff0dea3c6c6bb848d10be3e7c4a788c901ca28f47ab8dc713ae236c84092071eb23d9c42f92790dfe456453386ed0a7a423412986fd1b3a3dba846c6ed0a7a42327b7cacb163e2adc4f586f50dee39947b18a291bae1be457989d70de2) (q (ReplayFast.packedGroup 6 0x2fbc380517b9e8224b284bcf111aa92fbe5f790970de61bd482b917b17de1bac84b86f50dde46bc37b86ff202a0af4703929d085a426a8d7d17b049a1bfa82dc4b709ee10ec82d517b8dea1bac84b917b17de1bcc8d786fb1e2647147fc4f138dea1bac84b917b0df63fe437b86eb212e1bcc5f786ef0dfe1bd412986fd22f61bec0fa84311e4a19bc7898e0d1f8628a48d2852b2426299c55b8bfd17f20af43768af31bca28f4722894f1d354716375917b0df607d4218852b1e4a471412986fea38b1bf48e2866f0872321c34586ff1e26469434f86991c1a44543768fcd20e648a42bc9175070213347574e45825e04b4722920497df1bec84b86f517de3ed437586f5212e1bcc29586ef2426405437b4bef9dce1baa7dac6f70de61bd4375909722f607d437f902b1f6a357c3768bef147a43a429f90b919423fe437586f5212e1bcc37e85770dda2fbc8bd902b0a7e42e46b1928d1f9943a637a86eb0a561bbc90982bd1bc61bd4375852b0dde484c15e91890dda2fbc81586fd156e3c9487490fd1bfe14f48d3894f071a28a4579921a9f6b1bdc37990970dfe1bac37a8fb5234a07d463e86ed1bcb1bf437886b3096e1bac295853d245e1bbc909906d057a336c6f29185255531f66bd8e0721b93ed6375909722f61bd2955d2ab1f6946be8d786f6a0171acc221853b201548a637583bb245146be8d790970dea3fc437651afa35e1bea6cdcd9b1a6a440a8d7d1af0dd61bd47739096a35f1bb437786ff15e61bac8d78c7d0df233e455b81f51abe1bf415e8a29212e1bd4379894f0a562fbc9098de5147a486e5338e9b91b6217c4ea88491ea2462c5f28f431d363d7490b90bf1bae249437590a5119238dc8ff8f3913be486a63ed0971dd21baa8d7d0970dda1bc477486eaa1fb4694836902c973b2e7455b4d359a6a472281dca3d1ed946f68de903a9e5f126c797521ba58e486a7f9ce4d057a3fca84bc6f50d0a1bac1a686f30a5a1bec84b927d0df243f42b5860d1f96448421491af18fa302491c51af8dfe425c12986fb147a49f437c8e61144e243c42488c92302245c7a88f75206e27546758f5d0dd61bcc37b8d7711b23d148d78dd71ed21bbc73892370dea1834342834d0ad63a742968fcb2166307c625901f14ce27ac579913f18a61bb442f90a5244e277c4f992111ef240a48d88f0d17a2445471a50978dd61bcc8d289d50dd6425c4f5890f1192460448b8f511eea40dc37f86f30dee35dc46c8f450dde39c491b917d19d63d748d786f50d0a44048588daf0a5a0d346c1846514ce183437e8d9d15961bec5799167229a44fc95490130baa33e46ea8ff8a027289c93a8a3d20262adc31992c5210d37567928db4a12f1bdc51489d510923d444878ceb1eea23248c090371eba1bac37f86fb0df21bb4852885f212e37546e592ad217e375c51e8a670de607d463b88db19f22adc37e8d9d15962bcc4f5917d1a6e2fe45f98e772026253c7684d3793aa27ac8be8a6714521bf46ce8acb15e6243c69b8f491e5a49ac93a4dd58dd61bfc37d86f90dda429442f86f3234a232442481f518ee236c67c8ab7121e1bc4491853d1baa48648c2926d1a6d486637586ff0df61be437690a50de607d463b885f1092232446d890f124637548d28cf9156e14b437a914d1a6f28a44ea8f51121e3dd48c09037212e34dc53386fd1b3a2b2c57989eb22fa28f47a4925924ea4864935d047227d31de6d591151ff23c9423286eb0a5a1bd48d29087230a1bb4635853f24da2f32843c6f50d0a1bac1a690870ace31da8d7c9eb1ec6438c6828b7b235e48da7a4c9d51ea2243c6758f75230240dc7ae90bf1bae1bd48098a5121de452c90c8f48a4371bf46ce8acb243649ac7b6901321f639846cd8a291a2d3fbe48788c912463cfc3788fef24c53ef694f86f89aeb212442f8dd4a3a31bac1dd852d23a1417e1268f08a067197c56651838de2460c64f52b7921e23248c08917212e34848b490ab121e4adc8b4903322953bb6379810d0de214f437f8dbf057a0934776528b93d647c4824928aa46f243c91b919899d73dd47a14d8f872a37127dcd19b021a395a8f2cf3d08ed31de63b8e9c9da349d48e58d0516f245848b45089a19a34526fdc8d91bf61bba8fcd0f9254647e25c9d2a9172639948444d9b8dfa2b2c6cd4cdda1f2337455f8cb915aa3b447958b7923c9466695691991a6d37ee4648e711bf537ce6f98c9ca53f355494f4e6d958239b266ecaeb1b3a33726f7d0df1ef636745664b9d9b4a2e72612cf51237d42ee90390ba9a2f28c48818a451eb13b1e7638d171849462e4649180996f39a43794edf845636c27a9ced11ea5364e6c98ede997338ec65c4ed1a3d649247685271a4e232dc8c54cb99e9e32e27bccacd0dfa28f47ab9023220633245188a451ef1366e8cb8d9d1b353de67bc90f9156e48846d28d9a9ef328f45668a452392440c8cb8f7b19ba3de265acd311969366e7bb8d9a99bb2b3437e8aeb15da2b84571904515aa0a3c66e4c919e9a34ba7bccf7f1ef132e67a68cd49a4f29147eb91f6a457232468e4f49a4b2277c7b689f321f63ddc7bf8cd51e9a3d2457591972206408c7ac8a53148a17ec91550139ed2408c87d90129b373dfc5758f7999aa3d247a650f7957e43da65aca5b19693cae7958ae89e6f3cdc7bc4e6d9e6e) (ReplayFast.packedGroup 6 0x1a9c21986ff04a640a480f8bdb1e6a3f8c71e8647246a3392693cacb10be349c92c90231ee63ddc7bf8cd51e9a46ac8cb8a672205374651e89d70de61bd45dc894f1cd223644648d2b0dde39c47c090bb242e42fc6228e611a7e1bfc37b91c9144e3b742e08ab7086614a423286fd159a094c5ed8ced182e355442f8d2724b2408c7b986fb14ce08ac88191971bde3dfc66a8f4d235647ac84c90a9071637428e4c1f50df5311669f86f903ea1bea949d293147a29126add0f91ab53d1e7bb92931e8d3eae7d592689a7f1bd469f86fb04561bcc73486ef0de214ec25b8db120de3f82934d269220633246228b9d2391356e66492211e6e2de2911d0fb22064a6e7bb8f47a32e2de67bf8b789e973d2c7a38cd49a7f1bfc38086f50df608ac6d88085010e2efc78482e71a7e1bec37986f5045636c40428087177e39a437786ed0a7e4a6c9118fe11cc2275c5dc894f11b2217c61191ad1ce2232493c9203242e42fc232852925023e147398a3d1ab61bdc7328f690972466c88e915b1de23c7c5338ab721b210cc87d90412532351c8818e0b20460e5493a92311942289c0f28c6f259644d472452238df608ac379906f1b614a6e38086fd0df61bd411586f31cd21bbc12982f91b624a6c83786ed0a7e3f825bcd1ab1a5f3d3466a4c45a046440c8cb8c451ef629147bf91f71a5e2de47eb8f4d23d646aa69fcd3f0dfd324605292149a7f1be437a86fb0e0234fc0428087177e0ba47844c45988a465c5708def192145de8fd92a123be47da8cecf1f0dda0e7c9264dd19fb63742942c4330a524a1286cc5290dde11945fc8bfd2402388c86c8f251e792f6637784650a7e2f62669cee119a63b6a882d1050dfd363e3768ba71b1e4262850c8c92141436637784650a7e44746d68d6320aa43648ce8d4e9a8b1bbc65090551a8936be9128fa29e231bbc24f8f109a4f249437891ef1bcd425e377854521c2425a7acca2724b2412451386f920463d646938daea02f0d2c24f901719f93a8e93c91a299fb0d2c67e51efa35a236437788c91ce249e48f74dff9cc249a2791cfa70c6d301e5c78c069adb1bac83692bea20b09348824b7b9a0a2dec6858d6ca2472b9c5ce8f2aa39329148e49103199243e479b9221192146e68b491b923453cbe7ab9275234645f4487913913ad3c368818f19a32e46aa840d1f121012f8e77790809e4f481c84051f1a316481a611cf9f240d45b6217916ca347468c6f38c2323e1342e6828b7922c1484651e92111a6a2914685504d97de089c375914b209a0ff40c28f2717c546d65f991b49c6f249471b86f09e4f3c9c78c4cd999b21bb26efcddf0ddd348637683fd1b1d4a869338faa9ed739847b5515f87de457a711ce230eb233ba8afc3ed1ac931168cb8f7b1efe34bc7a691ab1c662b8c8228c452079383e70786fd0e021bfc8af86f1021a30ea648d1ab24ba3242707c6ed0dd61bcc1dd894f144e1be437e87010dfe094c8af86f105f2249442490a510be48ac5668bef0dee39947cb8e0f2542232455b91570dde23640868e7123a214b480e8d21220235747868f391f0a36bc7028e031aaa3cbc8918f232022275c6ff875b19ea3f6c2b1926713d648748ba8d5314ce3a8c8bb91f71a66488c0f1890f147a3d4a823c0e51f5132e67988d30a4f71bdc15981e11d29396e46c8f38a48f299c92392209d133a24650515f8df61bf438086ed0dd6457c72d86ef0de612dc93d515fa2be2fbc37b8e650dd6396c37786ff13d6212442f86ed214a253c46c92b71ea248ac5f2890f206e485c94886f91cc228f48478f631ed2289c7ab902314ce440c66486fd0e020ad45668e712562232455b9263232e47ec7bd91f71efe291466a90f91e9a325e81e8e329cb71bcc37d86f70dfe1bf438086ed0dd635dc8af86f89df72b9c71d51c7947a471a8ccd1a3233136de3758db724da33d47784f5d9ea248ac5f28f431e823d7490b90bf1dba375c5288a5321de49642fd8efaa2bf1bcc29e83bb0a5a3f2c8af8e80a4f71bb437586f308ca49ea913d227254a278472d50c98df62db48644f4f95da3d3a719caed1c6538ee5768e3aa4bb2bac7a751ab95d638ca7b6cac115a938b655f8e2ca58f27849634f7f95e63dfa7a5caf31e954aa69548f6ca38f471c7b64dd79bae3db27b4d2a91ed13dae8e38f6a9e833d048d55203a40646aa8e6d1cd24b948469088a329e633cc437b500b896e402a76dd0b51db53fde9158ff6a0b71acc82d505fa0be1c027f9c2b51fe538665f58e189927324c64b504f959a2b0456a8aed209e32e294fcccd0ddd3cbe37c90b10a5a1194797929ea2cb45948238e84a4931bac29984331c4a3b9c5f792491cee078c8938d0f0d12394a66cc35719b13b6e76d8ee09cdf12742508e6e97df1bdc37a8bef1e3a3fc43764bef8dfe1bcc37d87010df207d437586f51e3a43747038bef234a35ec376810d1bc93cfe42486eb0dda217c8528f3e9e3b2fbc38086eb1e3a043437886f30a76466c8158c609e3b1bfc37b89d50dde3d448c58bef0e02243c7ba90371e3a1bcc086910f13d645f4675894f1ece42fc4918917125a299c37586ed214a35d48f8928b13be2e4c601903b234a14b46bb8eed14522bcc55b8a3121f6366a887c70117de043437886f323361bac2968fcb234a443a855d1eb242a3f5c855919297df))) (q (ReplayFast.packedGroup 6 0x4adc88c89eb25223fbc4a78849234a217c37586ed214a28a495b89eb0dee232468f86f905d207d45658f091e4a3cec51e894f10923d448d2890f1eea217c37586ed214a48ac81b92171eae4a445f78e65211e4464379853d044e383c6ce88db24d93fbe7f786ed05d2383c7f48f3b23363c947474fef91b63fbc37b8bef1cca27ac7078a291b3a47ec53392229e77383c3798de90dd614b43598f3b08ca35bc26091671ac63a62936ca671de2422c911926d21de47ec8a592629a3f3d448d2890f1eea3bcc68f894f242e3d6c3788dcb124a217c915900922d244645148acb1c1e36745f788c91e7e464496386f713d639948fd8a67244546968d286f69cef44fc73b8d5aa34b1bcc37591a521ba40ac2328e510dd93bee8cb8efaa34b1bbc3808bef0dd6310c37c91a522363c7c666884911b6462c7a8870117de1bbc37f8c430df2253c37590dd0dda3ba47af82bd1192429442f8ff71c6e446449286f122363c7c7078dc71b3a46942198ab71452299c2958e65215e3c941298acb20da38e4909918919d2459479c92c7244627ac8fd4e3997de1bfc38086fb0dde0af471c8c9513ae1bac62186f9234a42bc1298acb1092236c8c58f51129e43743768ee91ebe2324852885f1fee38dc88c89250de2383c6e38d9d156e28a45338e6523f2373c7a04ccd999a49b271cc9d70dfe1c0437786fb17de0af43758c430df2469485782531596097c86e86ed1dd21bc4852911b047e217c7078dc71b3a089c4a788db11922adc533852b1cca38e47238eb11d4a3aac95a5223a4ea47dc9114dd99bb63762857c70108664ae48578d3d0dfe2fbc95d86eb0a5643743808e0f1b8e0af47d98e4f257a12ec8e1909d182e3eec5e74f418dd61bb485288c910923d448c08be510be3d047a18f5b13ae42fc38086ff049a383c6b188db1e4a2fbc11381f5145210cc29591571f7e18f47018fdb174a41348f68d191ce64964933894f23d1499e4eb86ff1c1e09346ce825315962adc5148bef1cca499c95091c71a6a3dcc7bb8f7f19aa3d348d59197243a4842666cccd2369459e5f786eb234a446c690cf1f1a413cee37586ed07763cea86ed0dd0df2459c2fa929f0dde1bcc23286eb071a1bec29987010dfe1bb41dd853f218a3f941fe83951dca34846db8c810c0e354c78b84c5098e32241018da719823b6a8b3d0dd0df24a7c3778e0f22ce48bc3765167a1ba1be451386f30dd61bb41dd8e61129e21247a888c923022f9494f88d91e8a1bbc7389203242e3d0c7ad86eb071a14cc8b389d7217e1bcc23292811f0a4964717892514ce1c0470786ed10be42948e890711e7237849508dff22063324869901f1596491c7bb8b78a1a71bac29986ff1c1e2fbc8ab82a721a63e548ca529f98861bca86ec6f317de1c0488d8f1f0dd633cc88b90dd236a49b4690929ea1bb1bac3808bef0dfe1bb485288c910923d448c08be510be3d047a1894f242e3d6c88d8f1f19e6445c2198a670a66399470790dd1c0e14542328fcb2576441437788db159635b47928ab7188638dc83690d10de224946ce8a29223236645fa839b1ac63f2471485610aba275c8ff9038a1bb1c0437f8bef19e61bac37690a5119221247a8918117ca217c7a08f43129e485c7ad9117147a10cc53386fb0a66399470792450de2249486e917b1ce240747128de722f2374c6f09119156e2b2c773924913ae39cc7b490fb1eee3dfc66a8f4d2356465c881902324ea32fc51492671886396a86ec6eb17de1c043778dc721ba275c7078d9d156e310c37f82bd11b61bb485286fb223608fc464885f044e253c5338e651c8e407c7d98ea51d622b2c12f80e5256a3ea475550399e7247e2755c8491c6e24947a8918117ca3d0490b8f431eb642fc51491f91e7223ac755903901da03bc8c14e47909238dc49288c91ea246045f28f41242e3d0c7ad86eb17de1c046e390dd13ae42fc7078d9d14522adc37f84331cca455c7238acb23f23ce40868dab11d64b0c6804bf58dd62fd45fb8c170a2a40b2723c6ff17de391c750904718753a6670786eb1d323be424d85791be53a6674c8e0ea36b1bac5fc91b4a5372adc822929a9bfb0d2c83551f9a58e49d493392a12447471c69a92229f37465c7bd8f7f19aa3d348d58e3315c22b8c822903d1f3647e269fd29d202d477e8fd91dea39b27ac7ab4f479ee63d1a8efccbf23be4732845d0232206465c8d58f4d19aa49747bb90fb238e422c95450a191b242843774efba4ba40f477d4f658dda1bbc1aa8f651ffd4abe29f84b7088631a49574d2fa4ba3bee77d8d2e97731c043798e690dde2ee429d84b70dea1bfc37b8d3f08ca14a46fe86fb20de3b0410181f50dda1be494286ef08ca14ec359905b19a54a1637e82b504a63e5c60d8ced0d4e4a12669d11d228933b621986a719da305c6aa8ca11c4237b26add2591ab52ee63788bb90dda334c69f81f50df5334e37c86a71a7e17043798e690dde14fc37f824d0dea0a9c219852908ca1bdc7cb92b10dfa393488e8e231aaa334c1c58bd91a8a48c488a856903ca37dc7248cf5178a09b48568b989ab7412481191f7220629146ad4bb98de639a437786ed0a7e2adc51e89d70dea2ee44a788d9119234ac7388f812176485c85f84650dfe1bdc69f8c450b8239848e48a271dba37446ce90d9223a355469386ef1b5a) (q (ReplayFast.packedGroup 6 0x29148f992211ef6413c7998d31243a3b1493f8e41212e31ec9588ae318a13b1637e82b50dda080c61e91f5219a078c0df8bb51d8a36246568e88a25f1c0451e8e8f1cc24a0c513894f119234ac6bb91bf17ca243c81b9217211e23644258f450dde39c48d191191dba457410184650a7608ac6c2912f0e02080c7478d770dde119429d824d054e32f46c490e11eca30da897cab714ce2f0c87d86ed225e0e7c4f58f572046440c64389eb10be1bb435886b30d5a363c37e8acd1eee476c77d927123e6498c8bb4c8798823e6481f8d711752321c566929aa1272adc8cb8bf717f6426492e8cd523563d3292acab7245b47cc77d4c51956e3d1a6cbc6ed073e1bbc232853b0d6631a48aa8bd91b2e329461a8d8118a12f7e377849b21c233c479e92b125362b2c8b68acc9b0b3c7c6c2528383ea1c02747c6f903ea1c02966c6ef0a76480487050b38dde4154376839f1942305485951a58dde39a44878eee97732ee48d24ff98e023fe412f826125993fe638086f724a2457437986ed0a7a08ac95d8ff91e163a3c9418d77222a2f7c3778d09073e37c470581e1245a36c492a8ba92126387483792bd02b63a347ea8bc71aba04b437e8ea9088637a42518d471b8e377c3288d48978f1bbc376839f1c1614f45f88d47178e3e4c83192d49be31bcc88a8d770dde1bb4684839f1c1614f46d88ef1175241bc8668cdb225e3eb468a8dbb1c9a1bf48708de91a8e30da928d2510e0147668ec8cb49c63445468d4c99872a3592737c4651c461a2c21c8fad0a7e18641f48c75187a39bc2f98c99189a38c27ecd1f713d641226acd06f0de547ce51e8e6123e544c637691310de130ae37686f1072630ac7804bd397a63b4a855d0ab1a613fae5b78b711fd52db637d8bef16da2dcc0428d589ff31c0437c8fd31ff145b68148d48a24314b48904e278df217c47134efd85d207d488a90e517fe1bc2967d0491b2139be37785f11cde4b3c7204e339ef638ca65ac6f9144e398465a4bb58dfa0ad4129914901722ed41658d8698a345d464e52d58dde14ec21b92d51e0631446268efd1e7a18da70ac6ef1c2a44ea92bc6b3220e495a863c6f1088615141c98efe97a72f4c8634c878886384c88e8c870d1619148b690409b23243c6c84f938dda0e7c92690f320352fc63788bf11f2540168028fd89b8f1bb41cf91451ace49326b2c5ef0c3235927a5c22b224931fe63f91249f330e7c89285e89b2347dc5bd91769a371bb4378839f1a36382c6c84c7fa36e399a6b5c6f10d6635ac7084d1b8dda1bc41cf8e0b1c2137e624d8d4ea4033cf49004dd98dfa0e7c37882f91d7237628dec145237a1bc2767cd6320aa328421c8ece987330e43788d8d072e37e265ed1150d6632f437e4eb79aae2e2c7494d978dde44746cb91549f1b3e3475b4e699cd246925e3cef11e3e31025d9c08704522ecc7ee8d41178d3e4637a89d71cca3e447b14ea39a3a1bbc46c8e711d4535fe7ba90371cba35fc7c05295a10a08a494a86f89f431be40c18fa09a53217c376890f234645a46948c3f1a354a5637a856b2529466648791591eea46b481b88d90dde2324738927923312eee5dd8c7e996f32dc7cc86eea2471be411490c69c673db471991231e9539a673486f297df2fbc37986ff1b8e094c6f891a5147a383c814894f1b3a3d444878f750dd623248588d231ce2423c81b9217222e1be45138e6124c2236437b8f451cca3e5c5ed91a3156e446476e902b04063ef469286f11246299c87d89eb1e5e408c88190df1efe33547a691ab21ee43e452292a722ed3ef637c8e0f1a922adc5f786f71cca39845138d9d0dd63ef44eb8a6724b243ec811910321be3dfc66a8f4d235643dc87c8a4523ee27ac824502b8dfe2fbc3798dc7222e1be412986f717b6383c8148f970dd614b46f890b11b9a40ac17c86f10a7635bc8e18db51b6e1bb2930c6ff0de6445c37c8d770ded445e37586f30a5a37c437f8dc704a6445c93e9261233635bc3784df19b8e1bfc37782530de6383c6f88ec301ca373413990a517de3ebc8a050a58df235dc37b4dc7929e21247a891a5121e3dd46e38c25206e485c4f586eb0dda4294377885f11b24adc948908f21c61bdc56588c91ce24a948ef91fb188607d437c8a27147a39847b59177204629149498e0f1b3a33247bb8e611efe33547a691ab2442299c87c4c438dd61bcc2968dc70dde1bb429f83bb234a11946df8c43156e2124852885f129e236495b89eb1ce2243c46492a523f61bdc7a88f75184a40dc90b929123be423c8718acb1c1e36749118f6b1bfe253c4248f51234a243c7ba8dc7184a40dc90b89eb0dd61bb485286ef10be236495b9291211e438c73888c9254a1bdc91186f30a5a14fc1dd84651b7e2b2c37f8cf9156e27ac8ef8e611c1e367451e8a67211537fe51391771bfe3dcc7bb8f7f19aa3d345338f0c98871bfc928c24d24a1488e42486eb0dda42946e386ef234a217c4a788d9256e27ac738890f11924a948fd86f30a5a14fc1dd84651b7e3d447ba8c25206e485c948908f21c62fbc37b8e651596383c6ce86ff0df228a467c8ab714ce488a82fc2e720bd371e3798dc718861bda6e3c6f9222e2fbc6e38ab72455445e5f786eb222e33ca915c94f10923d448d2890f1eea217c37586ed214a48ac81b9217211e347c37c81f51596) (ReplayFast.packedGroup 6 0x4ae47514d1d97de3f7495c86f30dda1bf45338fcb1ab227ac51e8a270df239844ea894f10be45644648d1d17ca3d0c7b39245121e40dc90b90bf1dba3d5c81191031ee2412456688d924f24a0c6d28ecb1eee248c6c891f32442497466a91ab1e994a0e51e8a270df239844ea885f22b2232468e8be51e863d9c81b9217217e3b747ab902322063dc482486f5159a2adc7cd4d4191923a8a796cacd147a289c37c8e6110be456468e8be51e863d9c81b9217217e3b747ab902322063dc48cb8f7b11b24a9479691771fa247cc522904f19ba42ae7998cab21554916379852924893a3e7a68cd4a3831c040ff8bef02223f72707ce0f0dfa470495d885f22b21bb44a78a67159a3a3c70786fd23820ad46a04e8f9d1e4a0c63088c91aee289c25b8d1d0dde23648cc8a3d121e2f948478e7124f20e7c7308ea31d2627ac8718f5709ba13842728cbd1dba408c49d8e5912462adc87d910323fa465c8c88f7b22ee3f448f98fb72132413c7728f33109632e2749ce0f0dfa470495d82b510be45644a78a67010e3a3c941870118c235c44648d77144e080c6ab84b71d2634743778a3d121e466424f849b17ca39848ae91db211e3a8c6aa89eb21c630f48fa8edd219a31d40f181e103be07745da8fad19ee327c0248cad00c2343482a8c6d15c6390c7328acd1b12339c6ad4e439c863af483e8e0905963f1c05d8bc09d27299c7078701147a3a3c7309283144e217c8ac88c91a3a2f944a78c61096e243c8478d7723321bbc8718edd13d63a8c7ab902322063dc40438d5704061bf48e092bb0a7a2b3474990cd033e179c2f88d39241e498c1aa8bdf1aa9498e2f88e61144e217c8ac88c91a3a2f9425b890f211e466437790e31dba27ac7518f572046440c7b88e7111b214f482e8f0f205a138c425892324c63cc48bb8d331a6232d479992211c653a4e707915d0dfa0ad478f8df51d26458c93d8bb522a6077c69d8fad19ee33442718fff00923e1c83e80a31a2205a417a8fc71e0a31cc70e91e09a83021c10c8de3176235047ee86f9179235dc749916319ee3e247944fb18222355a73dc2030e0135c61cf86fd056a2f0c7478ba9219a35c410c8e7b257d35c67478701073e2ea486682031ae235dc377903f20aa1bf48ed8253056a2f0c8ae84650a7608ac7d88caf20ba10dc68a915303c234ec12080611b8a3f546e08da89f631c041cf82031d1e35dc3778bc30a7631025e1c701129e23246958e8f1aee46fc5f28c61096e243c81b9217211e12fc7308a3d04061bbc232853b1ce223649418a271cca08ac8378ec10a1e299c8b78bc30dda217c1cf83bb17363a8c4258fb122323b746b386fd04a644cc37e82531aee1bbc232853b21c23cf48935133a266498c96392752046440c7b88e1b1f3240fc6aa9055182a47947884d678d66359a630c70104063a3c6bb86ef08ca14ec1158c6120de3b04376839f07820f0c96686b308863bd46349155223a30846b39145189a384c3288eaea59b318437683bb0e020e7c8378ec1040608040ff8e8f1aee1bbc23286fd04a64b34748911324d21c0451e8e8f1cc24a0c513894f1aee1bbc73888c91a5646fc5f288d90456318442f92792406485c7938f5b259a32dc48791a322323b7456686fd0dda0eec1cf906f178645bc533853b13d63d5c81191031ee2386c6238ecb253549a693485f11ae23ec483d92651eaa380c6539173193549a651e8e8f1cc24a0c513894f1aee1bbc73888c91a5646fc5f288d910be49e490192171e4e3d6c65b890f2346446476e8acd0dda0eec4258a671cca44cc93192c724ea27ac8fd917724d14b3638086fd04a63a3c6bb86ef1ce2232469591bf17ca2364630885f24f2480c793894f242e3d6c37683bb109641bc5338ec11cc228f41019283144e399428992cd222a36a460d86fd056a35dc3778e711a5646fc5f288d910be49e490192170dda0e7c51392751f4617c42f589eb219a3d5c5db8dae9f471bbc7388d2b237e2f9446c885f24f2480c90b86ed22663e8c4f592909837408c8818c1b1ee2438c6eb4c1b8e021bf412982b51836144c11586ed073e41bc76082031d1e35dc37784650a762f7c859870104561bb41dd906f178645bc70d50b39f3240fc6b88d5520aa305423b52cd8dda0e7c6bb86ef08ca14ec81f8d71259a42ca6d4c6ef08ca4b3270dcacd0dfa457465e8ab7232e3dec7e88ae115c6386c6d4828f02b63b1c04f8c909fa3465c92e8cd523563d32630ce8f0e02398451e894f040607fc4648d2b1aee46fc5f286ef08ca14ec73888d92506289c6308fe11fa23a04425890f2226320c2938f45206e423c8d1921722323b748978219010e299c7ee86ed10be430c653839f13d63d5c81191031ee22f7c6cb8acd243a1ac465e8ab7232e3dec849913324c645dc8f98efb170e2e9c7c1521d8dfa0ad45668e8f1aee1bbc29d84650e0228f4730894f119234ac8df8be5121e40dc90b9283144e23647a28e71234627ac7ab90232206423c88c8edd1ee22f7c376839f10be080c90e85f1187a47d48668c6d176a2b8c9128d3b1eee498c5bb917724a9487638086ed073e3a3c6bb86ef0a76119451e8e61129e232469591bf17ca243c81b92172506289c46c8f451ce2468c4f58f572046440c84791191dba3dc45ef82031882186c37e82b5159a217c899926322ee)))) (q (q (ReplayFast.packedGroup 6 0x36b66d68ce4a177043485d524f9fd642345df924ea1773c2c6828b831702253c4ea8fa510be46b47938f67241227ac85d921722fa3da451e8b7d14ce344c82f8d29156e289c87d92752046440c94c4f0b97de28f44f58b7d1f4a1bbc5338b831a26253c115885f235a308c785890f206e48f490b92251b62021c77f922516da2fbc11586f71b62021c5df8dcd1f4a1bbc379846517a62e0c5c08d3b05f237c43784eff8dfa3bfc086905f1a523fe455b8a2721ce3b747ab90fb2046440c94c4eff97de1bc477f919b1ff1489637b8bef0dda2e0c5c08d3b1f4a1bbc37992251aae430c7d88bc31f4a1bbc379846517de39ec5e986f70dda14fc5c18b811a7632c478a82b5033e34546fa8df923cd3c565f78f0b244a355c3768fa50dde1bcc86184650a7e447451e8b7d1706344c4a7885f235a2364611890f206e485c0fa8a2713d63ec44648ea31eae408c91e8edd14ce440c66492791ce22f4c5c0921519622b2c7bb8f191efe0b9c96280bb256246ac78a8d871c9a48848de913b23e633c48634bc38dfa0ad40cf8eb91a2a37d43788bc3257d33c68bb8c13243d489637b8a3d16fa2e0c689894f1f4a217c61191ad1e16243c91e81f5144e3b7481b92170dde1bcc376853f13d6299c46484651d463d5c81191031992489424d8cf11c021bdc5c18b811a76067c6dd8b8b1af538069588f18a44b2fbc37b8a3d16fa2e0c689894f1f4a217c8d688d918463c2c4879037242e07d451389eb11923a8c7ab9023247a3b74533910319921bbc37984651ce21bb41158087224a39ec5e9853f170234ec90a8cb1244a479c37e8acd056a067c6dd8f771a2a2e2c700907f10962adc9528f1b1df5479e88e91e69e173e9437786f31e1639ec0fa922e9e173c2c7d286ef0de62fbc376853f1c0a466c1158db11ab23f82785cfa50dde1bcc5f78b6d045636c40438bbf1ff2442c78586f11c060be437e8dad1ec22ee4379923b0d0a41ac21985a3226d3d8637c8e1920d6415c6a38f609c0b1bcc70281f5245f41ac82b8f60a4ab1bf45668ecb1eee49527d2cbef17a61bcc6bb86f6a14729147a352cf921e468c967522da20648b26b7d1131add33f65fb8cfd179a444c851506983ea08a48348fa51d99419608e8733024d38be92c8e2e9ed328f47b450ff9aae43fa78dd17723e53bfe7f486eca01714ec2218bf9072e402c77f85051b0d4aa637d8cdb1b72470472a4c979e3e432a62fc6f10dda0e7c705853b17d22ea46a38c5f1f253c6656586fd156e367478c51bb9cd21bbc379853f173646ea7b8c253049a44e437e50f9a09247dc52290f91ee248846ad8f7b173a325c7bf4f699ed24aa47308f1a9d1f28a451e8dd6a1cf1bc449290e6a30323248c08f451d1d3a9e9518ea720c92ece37c86f30dda14fc8cd81f500c60ba408684cf17661bc49178dcd073e3c0437e4bd38df2018c17481f504522f4a75cc6fd05f2033475c5111821a444280ed11320393db67b68d2f1e9e2e747958e3a9e333ddc78c4d2997de43245f781f505d23fac8854f199e323dfa747d00923712dce5b981f505d204448854f4f9e9e3a3a92ed25d1d1d3dfe7bf8e8e9e03445417c8f009f273e4c3784df99bf21bba8c5d18b1a514a56115929497972f2c5dc4f619ec22ee2771cee3177137766ee8bb89fdb3fb437f4be997d22fc292bd2570e013aee6c687009c47388c3774ec19ab23b026a5cd4b0e0137f66fe8bb8a247448c5f75017a02e2ee2835d06b1771475e8eb8bb8a52f4a5c5dc51dd821a47727d2c2511f49477e8ef86f6a2ef45dc37b5057a0ae2ee270cce19177144e689c8bb89c0b38143804bbba2923e3416582d1177548f681b908f24793e367c68ebaa38347040ff8700a38347040fa8700a3831c0451386f92382299c5cb8e7b0de6253c5f78a3d010e3984376885f0a7a3f2c63486f713d63e4437f8e7b17de1bb47e586f7073e1be47ee8ca7010e1bcc6ac8b9704322efc5ec8d6513aa39ec37686f70df231a4379853d238235645338be717d63f3c37b8bef129e1bcc95c86f90bea429c96b8cad17e62fe437689eb18d21acc1cf853d10be398451e8a270dde2364671844306ae45d4957865b0c8a40b461a8c2f121e23248cc8acb15c6212c77f90b51eba3a8c6ad8e0321ae41627e7d2b90dde110c7e7835720aa3c3a5ecd2b917b2429c2bc90f319492f6637784430dda1bdc63486b30de614f42328bd920aa44ec6fc8cf122a61a3486690cb1cde14bc9004f918dea2ee47c8890f1dba1bfc5df8c611aee4aec46491990dde3a8c7ab902322063dc45ef90f319c60d5c7268d4f2562415455b90a71b3a437c32d8acb1fa132966528c9c9acb39ec5f786ed13d61bdc1cf86f91aca31a442f91590de614f46538e61010e28f44a78a27238235645338b971cca49144878f751e861bfc5df8c611aee23248cc84c10dde3a8c6628f571ec6375c81191031ee22f7c879900519c633642cd8c0b0b3a323c345849d20aa46dc6194bdf8de614f437b8d77257644743598d8117be355268ec6ed0a7a447437784c1073e359463486b309be34746b585791ace3604853861b0be6355482a8e15189a454268ec6ef0dda0d5c8ba8d4f186a4152922d1c1096e318437f4fcb8de635647e586f71c1e1bfa7e5c6f70dfa2fbc42f8fdd0dda253c3798d5911923f2c922890f1a3a) (q (ReplayFast.packedGroup 6 0x408c82488c9129e2f8c7b390bf1dba2b343798a672206217c87c927916f62f342888faa97530ad4129929c9ae3470411591251ae1395e3798e5719a24b4c3788f93238239ec5f4839f0dee0ad4129914f220e3bf429d8bef17521bdc15a825317de08ac81f8a67220e398451e894f0dee27ac7fc8a27121e248c77e885f235a402446c8b7d22b235fc90b89d522fa3b4481191031dde48f476e8acd0de2406c5fb8fd71a7245a487c501b8de6395c66886f1073e43ac9698f931cf62fa437b82b504a6441c29d8b7d17de355480d8c3d23ea433463a8c5b171a2eec83e8b9b2342327c16582d11ade2e8281fd29d220e1bdc3798b7d17de08ac7c98e7b045e421437891c122de395c668839f21d64b4c5f482b504a614ec81f8ffd1aaa30f48fa90cd18ea2e345dd8f8d20fa327c5ee82cb05a201847f38fc6a07f1bd496986f1073e40fc2f4901b1dae157c9264ba99f3244946aa8ba9249a3a0c8068c1506aa316c86a8ed91aa20b446b88c1c9f271bcc5f486f1073e1bdc15a8253229e441c77e853b17de34245d48f930de61bc4129919b0982470c92891070de20e7c37b8bef1a122ea43798be9056a094c8a78efd0a76317c7058d1b1a8e315c62d85e925aa355462083551d0641bc6a892951b613e4e7058d471f26406c8988c5718b60d54741900d182a41bc6a88edf1d2d3fe688386f70de61bc429d8bef03ea1bb41cf8d091c163fe41aa927d03ea2fbc35992570dfa094c15a8bff203208248338fdd1762392a93ecbe91a8e3e4c80d8d67233649f437e51078de21be488386f70df21bb43798be90de20e7c0fa8bef1a123fe41aa8fad045214ec5be82e900c63b4c5f086ed0de2110c6894be18dfa094c15a927d229e37348cd811117c24b4c5c785e90bca317460c90cd19c241a47668d1b17363ab47c68cc7246636fc6b78c2b0dea2f7463183d319422e440f78f8b17660a545de8e089dfb1bdc3788efd0dee35dc3794efd8df21bb47fc848b1a25441e35991071df9344e0fa86f317de3fac69490cf222a3ee27fcc6f30a762fbc9549018a303243c49186f1129e46027e9cfd31ff14aa66ac872525512e0e5658ecb156d2df65f786f7147a2df45c18d131a0a42ec0fa8a2713d63c2c4ea894f1f4a217c8d68c231a82243c81b921717023c9c7b392091dba299c6cf8f1f0dde1bcc376853f242a32c446484651d46356c5658acd04a60ad40cf8d7b223a3a546f58eb717ae3eb40888bad175637e48a38ca1222a0b2c17c900b0de1350685d81f51e163e9473d86f50dde32c437992971a81367e3798cb11f4a1bbc78586f51b3e42ec0fa8e7b252e350623285291799367e51e8b7d1706344c85d81f5144e2e044a78f0b13aa3e9442f91ad1e4e3d9c9048edd13d648545338d05121e367c56591ad184640dc90b8d411ab5367e37b8a3d16fa2e0c6898d05217607d451389eb1e1627544a78fa510be46b4611890f206e485c8be927520462e047938f6724123b74533910319921bbc37986ed0a7e1bd437c856b1cf6485412982b50d0a453c6cf8d251d962adc86f925d20521904627864f0c8e19247909040a4bb2adc5c08b7d242a2b348cb91ab24b9367e37b82531f4a1bbc37982b5229e3c2c85d819f13d627544a7885f235a2364611890f206e485c8be8a3d16fa2e0c68981f5144e2e047938f6724123b7490a8a670de2248c6cf9009159a3af45eb8e951ce2418275ec6ef1b3e2b34487885f235a248c80486ed0de20e7c4a78c23206e485c37981f5144e28f45c08b7d242a2e0c6898d0519623af4668918b209645a46ad518b8dde1bb429f918aa1773c2c4ea86f517de1bdc4f58b8116fa48547d288d90dde34146588b83129e1bcc72a8f1f0dda217c29f91ad18463c9c7b3920921761bf45668253056a067c8a78bd30dee42ec37e819f056a094c5f786ed1caa3c7c7d286ef0de644b437b90bb0dfa094c7d286ef0de60ad48a7819f17de1bb472a8f1f1e161bd46588b8116fa15ac83886a71bfa436c6fe86a71e161bd42b586f721761bf40cf825317de1bb472a8f1f1f4a1bbc6588b8116fa1bcc5f983951c16339421590771daa31e43428f22a1b7436c37e82b517022e0c5be8ed51c62368a86dd0db18f23ae4943868517aa3e9c9279067221218dc7148ecd1946409c6328e6aa1b71bbc376853f0de2400c68d839f194244549268e8321b6397a896c6f91fd640648968dd31ab22e143788f8d257e2f5c68a4bd3921e2f4c6e690370ad6445417c921717d21bc4491917d073e40247b48e0b1a8e40fc66790611d7a3e34668919b23864b0496a8ca123173a0c72f506197de2f4c0cf86f30dda14fc78f8a3d14ce2df45c18d131a0a253c5eb82831a2a2adc8308cdb21f6212c8378f77231640648248a27197e47dc811922c9bfb1a9c5f786f70dda42ec37e82b504a6395478f8fa50dde16f46fe8fa50dde415c3794dfd9bfa475c81f925f2192493c88a90d5175e31526fec6f3196237f465050bb9f4a1bbc5f78e551e3e367c5f786f721763fac8648b73249d42ee3798bef1caa3c7c7d286ef0dda42ec1cf8e0b17062e044a78f0b13aa217c8d68f271ece48246118a3d13d62df45338d131a0a1be451390cb1dba15e46d6890f24ee4a626cfc6ed0de62fbc3788d9f0d660e7c68d8bd30b7a359a93bd03724ed4a668818cc92531) (ReplayFast.packedGroup 6 0x415c82052af9bc60af45b786f30dda309483788d90dde3c1c6bd8eb3211a1be44a78ebb19de1194464901720ae39c47a292af1f092dbe3768de31af63acc8468cef1bc60af437786f30a7e2dbc783908d0df2119480b90570a523f846aa84b91c3e12e42948bb91a96132488a8d831b02339270fc4cb0df2405c6aa8bb91b0611ec1a2849d094246ec6a38d811bba1aac3578e1e99df1be45138acb1c9a0af4677890f17c628f44a78f191dde40dc42f91ac9e33485c66288c9129e217c7514cc59cc2331488c8edd156e398453390fb1e32440c81189eb1ead33be46c890f1dde1bbc379853f1cc228f477e894f17de119415382e70dea275446492b31ce233bc69592a31f0240dc4f5923d242e299c8be8edd1e8a49d48d1902316f533961a28ce496e7423489c86f896df043477e4e2d9c5a34ba846cefd03ea423412f82e91e1142368468b6f16e542368468bee9dfb2fbc77e86ef1df61be437b82bd257242ac4a78efd11b62df449186ef1cd2243c77d86f90dee217c8ac8d7f242e46947cf923d20120ba40fa8bef0452018c76989eb14521bc407290cf1192445493c91b91eae3a3c7e989d52092364469a912324163e8455b8f7323361bc437986ed0a7a07d45f78229147a0e7c6848fb925a6299c80c8ef12206356478c8c2b20ea426460390331ced448e7e98efb0df21bdc77e86ef25720ba40fa8bef0452018c769912316fa44ac928910b04be02146d08cff173e364c0ca50ab9bc6097c8464fd39df61be40fa86f11fa62fba77dcefd0dde1bcc6bb86f699bb2b348cb8a3d148a39848f98cdd1df642ac8274efd929e3bf446c8b7d1246400c48786f70de23e4c35988c91a5635fc90b8eef237e423c804901f09ba24ec8b49119147a3fe45138c231bae466c65e8ab7220e39848118f73159a27ac8ab8e6523ee275c7b9894f119234ac8df900922d2289c7308dfb232247ec8bb929314ce3e6a8fbc9eb144e41248fb929314ce43e28abcab71ce223245138e61129e1bd44ea90491e8a4b3c9498a671f35407e4a78efd11b22df44919003121e1bdc3788f930d661bf44648d2b1afe485c77791bf211e407c8ab82530de60ad48a78acd0d5a1ac47fc8a27220e398451e853b2302446476e918d187e10dc24d8c49184627ac9478ae32046313427e847b0a5e37ec8c89177148a4a4c7a38cc9156e3ddc7cb8f7f0dea27548d58dc323b248828c6d1071cc23fe45138a3d129e3bf446c8b7d1246400c48786f70de23e4c35986fd119234ac6bf92171dde46fc847918122323b7480f8253222a37348e08acd17de463449c893b1a1638ac0a789eb175208ac8ae82a319be45bc3854ba99cc2289c7ab902313aa299c5bd518d94ce441c7308a3d12461bdc77e8ff91f261bc43599003121e253c46c8b7d119234ac6bf9217237e46046119023144e3bbc84791191dba2b34881918d220e39847fc8a27147a253c77e88d916fa248c801890f0dee1bc47c986b30dfa23246958d7f242e3bbc8df908f2302446476e911504a6308c81191031992407c6e68e7b159a1ac4379853b0ad62ea48838e611ff2289c51e894f1dfa23645be89232006243c37b86f11f261acc37e88c91a5635fc90b8eef237e423c8c091191dba0ad461190232206332456692b1156e3e6c42f89eb25112ea65d48f9b156e2e741338f7723523dfc94791ab244247cc8fb89ff14023f5c85e913f0b6e324c6aa8c31236e3b828c6c6f513ae39944f590f8975327544f59048a51342849444c23944e4732801c6f70de23e4c35986fd04a61bcc15a914f1ff2441c5f790031846395473d91c1175244f480b86a71bb9308e3788f930d661bf41299115184639ec6e64c23929e3bf437b885f184646b48c6921722b249bc3768f1f14ce1bcc80186f1096e398c7c986b30dfa094c15a914f159a44547fc8a27220e398451e853b1246407c8ab91ef202e14a48b48d55223237b476e90cd20fa33446c58ced13d636947cb89d51ced3e4e7c98ff9220e3bf437b86ed0de21bf422186f308ca39645f48d810af2187c2fa8ef697d31bc422186f308ca39645f4853b17de38445cd835720ba336c9548db91b1a421461c8e349f273e4c63482530dee0ad43788e5708861bcc8a791071dfa14ec73d86ed073e2fa47f48e591e0634745cd8d811ace35541f78df89f273e4c3764c698dea395c37b82b50de6094c8a791071dfa1bc429d8bef0dda3e4c73d91c118d23d2c8f390cb0cb6388a72bce570dd936161158d849caf1bdc3798ff9220e1bc429d839f1f2639ec72b8bb9096e400c8038ba921d6135426984d7216a17c45d14e578dee35ec8838e611ff2289c51e894f1dfa23644878be317de1bcc3788f931cae466c6b889d51ece2df449188c91a5635fc90b90bf1dba46fc8048e5d14ce085c37a8e7b073e2b3415a8253229e14ec69c85e9187a47d44f590cd18ea2e348be8eb71f5a45847688bb520ba45a481192a316f7440c87c4d399cc2253c5f189d51ece248c4648d2b1afe485c85f8edd0dea2b3437886f30bea17c469c916924b2408c8818bcd0a2227ac82490f91e8a2dec7d54e5d8dee3e4c5f786f30de2395c8cd8d710dea275477e88d9121e3bbc8e08e7b056a094c8a78ff9144e441c7308a3d12462df44a78f990bea17c469c8e5d242e232469591bf201227ac8b4917d2396))) (q (q (ReplayFast.packedGroup 6 0x34a46bb86ef211a381c77e894f0de614fc88e9071121e372c6b183c11f0246446fd89250d663e74260920d1c6a332c80e8bfd20c93e0682f81f5144e1be47308a3d129e23246958d7711b21bbc7388f81240e1bcc73d908d1c0e14fc88e9071121e40dc90b908f1de6446476e8a671b2a0b9c55b90fb239a408c8818f3723e627ac8bb4f379e6e3bf26cad05f03ea289c37c8e61147a253c4648d2b1aee23643778e711f02481c3798e7b211a381c29f911d20e2243c81b9217211e358c77991191dba3bf46e58d2914ce2fbc6ca9297028a4b5c1bf8ee51f3a212c4928f4513d6217c90f8f571e6245dc8118d331a6232d49498f33199239b26b1c94f119234ac6bb88d90dde39c47c092070de6417c73d81f5211a381c29f911d20e2243c81b9217211e1be47308a271a52299c51e8efd16fa2fbc6b18bf9195a27ac8718edd1e4e417c0fa8a270df2398451e8d7711b2232469586ef1ce23e04903894f0de639ec8468e070a7e4474838890f211e40dc90b8d6317f22fec8f390e31dba27ac2fa8a671dfa2fbc70182e71cce2adc89290fb10be470493c8ea3243e3d5c8bb9023252647cc79b4f279b2a04fc7a291a31eae408c8818cc91e4e35f47e28c13243e47ec7538f369e4f417c0fa86f9147a253c4648d2b1aee23643778e711f02481c4879037242e289c8d18efd22d63c9c6624d638de6417c73d81f5211a381c6bb86ef0a7e4474838890f144e1be44648d2b11b239c47c08d291dfa253c5f78d631fb20b9c9628d9517fa38d27ecd2971c060b347ec8e231bf210bc79e90f49fb3481c81b9217147a38d46508fd92052463a87ac35721e94a5e4a788c91a5635dc46c86ef1ce23e0490386f320be39ec0fa908d1c0e14fc88e9071121e40dc90b8efd144e1be46948a3d17de45ac6ca8bfd1fb238d2838c6f920e24a5c70c505f9dfa2fbc82f8feb21922efc1748f08a0bf3bf482f86f9144e35dc46c88c91a561bbc7388f811e4e253c903885f24f2480c90b8a3d1dfa44e4487810d2346357c6624e199c323eec5e54d299dfa043469486f91ab644e46ad8bb91dfa043469486f9211a10d46bb86ef1c0e1bcc12692c52042415c29491511ae6128424e86ed1c6a41048eb8c990c36478a6adc90f1dfa043469486f91aee1bbc8468e07129e1bcc5f78d5b1e4a40a4310861f1caa3bf46ad8f2523ba40a46bb88d9121e2f8c0868d29144e1be48468bab086a1bbc51e8e0716fa253c3798bef1cf607fc6ab8fdd11922e248b78e711a563e0473c92171de633141738d7d19764acc135826f0c5e18b47f682f723aa44843858f7d205e332c6834e55a0be39546e68f1f0dda217c88a853f173646b488990e7088633648798c97233a351c8aa8651206a30da889c94f121e35dc77791ad206e485c5f18efd021a34a437c8a27147a3312779cd2b1f02253c7a291a29fb32f8c96286b321ce33126adcd7711b2243c7778efd021a34a437c84350dde253c6ad8fd911924b143598e711a563bcc7c0921721ce444c1298bdb0c92385a889cbe31dfa04346948a270df228f44a78cc49fb33f648898d9d1aee23644878eef1dfa043469486f91cc2289c8468bab0dde28f45be894f0de62fbc73d81ff1aae3f744648e710a5a34ac7c0908f206e3d1490b91a322323b7473284351dfa45ac765811b1c7e3b22732cacb1cca2dfc692824d256609ac888905919561bb47a58ff31d3d349677e810d1a521be45138a3d129e243c6bb88d91dde232469586ef1ce23e0481b92171e8a468c5f18cc49fb33bf40868d290df242345d584351aee1bbc7038bef1fb2094c6af916b1d963494939820103fe046408d80871c7e2f6c8b686f5182e474c6c190c119360f346904fd9921e3bf4086908d17563f645ba8b7121fe3b3a7ecd08d17562fbc7ee8fd91dfa043469486f9211a2eac21a8d770dde381c3798bef1cf6355c5c48f7504d609bc8ea8c6b22a22f34250849d093617d4376853f23ce326430d8c7e9eeb253c4878d7711b23bbc4648d2b0dde39c47c09037242e2f8c77e810d1a521be45138a3d1e8a468c6624d5b921e3bf4086905f1abe3b3a7a5c6f91cc2289c5338a3d17de41044f58f4b13aa356a732c2e71cc93b3e77e810d1a523b3a732cab71192367477e810d1a521be47308a27086a35dc51e894f1c7e1bd44eb8e6510be3dd27ecc90f1dfa0434694905f1d9f253c6bb8eef10be46b481b921717c6289c37c8a3d11923a8c6624d779dfa1bcc6bb86f9021a34a25fecbfd085e3b3a7bacd2b1eea46fc8479037242e42fc76e8ea324b23f6481190a2a11b423437e8d7b0ded423684686f91bc61bcc6bb86f69bc7253c6f1908d0df23dc44878eef119234ac8df9037242e2f8c1268253144e28f442f8ea31989378e6f186f69e6f367479b8f7f235643dc5c192209cdb39b46f78ecb15963dec7b64def9cda2adc6ce8def1c59378e3768de31af63acc8468cef1bc62dbc9578d7b15963acc84682bd11b21bcc8f89081184a0f0c377853f14ce41bc72686f91cc2289c51e894f1ce2119489c82a713aa23247b38f452406485c88c8e2f24b2408c8818f1103a227ac4ff90f89e231be47118f111aaa2ee475d913d1dc6457c2af8d6923754abe77e810d1bc635ec759908d0dda4abc78f8cef1bc61bb415e86ef1e0e423437c86f316e611949629021202e) (ReplayFast.packedGroup 5 0x408c7b98cab1bb63f5c5f982b5257a04346e58acd1c0e249491389eb1b223cc45229293196a465c81e8f7b1a5e413c90a919f00c233f44eb513d97e615ac89e8c5919f9440682f86fd04a63bf417c8e69056a42346e692bd22e21bbc37991011096417c37e82531dfa0be48728a270df2398451e894f121e42346e6917111b23bbc4648d2b237e40dc90b908f0dde39c47a291a322323b745f78b7d195e40946be9045156e2b3442f92a5239a408c4f59177148a3d1a6aac94f1cd2243c8468efd20be1bf417c82531b9a45c446c8eef119234ac8df9037242e423c3778e7121ca1be47308d7d156e289c5668a3d1e8a468c88c8edd1aaa299c8e090fb243e49644f589d7239a47ec8bb902325263e6a6aace69121e423477e905f0dfa0be41298dcd22e21bbc738894f119234ac8df88d921ca45ac70186f91aaa3f6c808884b1e8a468c5f78d7d16fa07fc6fb8e67156e0b8c8ee86ed19be2fbc77e905f0dfa0be47348d7d22d6380c12990e50df23554733908d021a37348b886ef1fb61bb489286f30a7e289c7308a3d129e243c46c8eef119234ac8df9037242e423c7388f452346446476e8ee1156e0ad46b8921f13d6426496391df22ee408c9498f7314ce495266fc6f513aa182c5338cdf24b23e6435886ad24e227ac7965259959a3bf437e82f91afa2adc12990e5144e1be47308a3d129e243c8468dcd22e23bbc4648d2b237e40dc90b908f0dde39c48d191191dba43ec92c90232206465c7bd885f124a487c85092a113d6337284cc6ed213247ac613905103c642226b8cd7109ca31827edcbef16fa3bf4846905f0dfa094c17c8e6921ca45ac7018dcd03fe45c43778df70df235547338fdb0efa15a485486f513ae32848f58cad193e4524866925f20be1bf41298efd05f2439451386f91cc228f4487908d1b9a45c446c8eef129e232469591bf211e40dc90b90bf1dba1bbc7388d7d156e1bcc6ac8a671c1e217c87d892521ce49e44f592cf1eb24a4c92a525f8dda449492f4df78df2355473386f31bee350c7138fdb0ac615ac65090a90dea32b41bf9031185e327c8a490cd0bd636147608fdd22ea414a734cefd20be1bf48b58e690dde417c37e86f317de415c80c8dd30dda356429f8fe0a0af415c7018e690dde2ee482f86fd056a094c8468e0723ae34fc6ee50579cd21bbc82b86f2a3af39a437786f30df21bb429f8bb90efa182c3028e0323ae417c37e82b51dfa0be4129908d1c0e415c94e90171aaa328467d905f0dfa3b2c77e4cfb886633ec31b92531c4212742508679198630f46d38cd1191a322c6428d790bd60fb473e505f8dda417c0fa86f91cf6)) (q (ReplayFast.packedGroup 2 0x4af48808d551956376c3768e5919a241f46ec90cd1cd247046b884e70dea178c78f913c9cd3417c37e82531dfa0be473490e5144e1be47308a3d129e243c8468dcd22e2236477788c91a5646fc81b9217211e1bbc73886f31afa44046aa90b110963d148d191191dba2adc5be8bf717de1bb4907885f239a) (ReplayFast.packedGroup 1 0x1c0437d86ff0dee3bf482f86fd04a60be48468e7b1b99423682f86fd056a3bf417c8253211a381c5be86f317de0434872916b1b9a1be470191710dde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4042004804000000020000000000004000000004004000420100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4042004804000000020000000000004000000004004000420100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4042004804000000020000000000004000000004004000420100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 58, 74, 86, 122, 173, 206, 215, 218, 229, 234, 242] 0x4042004804000000020000000000004000000004004000420100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
