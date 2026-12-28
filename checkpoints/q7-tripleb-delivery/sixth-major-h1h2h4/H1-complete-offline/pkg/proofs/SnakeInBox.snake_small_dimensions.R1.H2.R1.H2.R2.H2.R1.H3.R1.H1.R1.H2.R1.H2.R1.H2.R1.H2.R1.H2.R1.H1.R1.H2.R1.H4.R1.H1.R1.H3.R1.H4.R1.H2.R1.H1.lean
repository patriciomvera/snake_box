import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c54869)) (.fork (leaf 0x1422644a889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x123816)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437831) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b452825) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc4581300)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43683d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdfdb836e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10616d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x108177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc5388f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12589a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3646a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da394668c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128820)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb7d68236)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x104147) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x124818)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc31833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10615d) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1622bc568ab)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144858))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe2dbe24e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7506a)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239452865)) (.fork (leaf 0x13625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xda19416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10218428821) (leaf 0x122814)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1d239c728e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe75c738c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da344668cb)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846c8a1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb5d64234)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc39867) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239464869)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd55a3246)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0xee1d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe0dba372)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc35867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104139) (leaf 0x6704e)) (.fork (leaf 0x1c629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16228448889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11d88a)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c45788f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcdd94242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15623445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1b235c6a8d3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x11018f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb9d6c236)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd219c32863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62744d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd8daa248)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x10e195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4d897) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe3dc024e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233448851)) (.fork (leaf 0xde19c2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x134838))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e29c4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xdedb624c)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x103145) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd1d9c244)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x1298a2)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844f899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2744680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ea1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd45a1246)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c718c7)) (.fork (leaf 0x16a2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b9370)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x5602c)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbdd742e6)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43b859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc588af) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x121892)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac3282d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c460881)) (.fork (leaf 0x1422744c821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce39471863)) (.fork (leaf 0x15e27c4780f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd7da8248)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2744a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c6589b)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec578ab)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe35bf24e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ca31452865)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e80c)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2ac4782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2744d81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12681c)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10d197) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd0d9a244)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xe7dc838e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c48821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb6d66234)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xea1942a845)) (.fork (leaf 0x1da2f45682d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd5da4346)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12789e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a22c448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xced96242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be36c6b8d3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe6dc638a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbbd702de)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104177) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc5588f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd9dac248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235462855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x104151) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe45c124e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43a86d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e81d) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdf5b736c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0x107145) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x1722644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd259d338)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x19a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe9dcc252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b6334658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x110a1f)) (.fork (leaf 0x1822844f899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb4561234)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1942a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c45688d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431843) (leaf 0x123896)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c436869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc4d82302)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe05b924c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10a16d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x4f01e)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea39471865)) (.fork (leaf 0x14224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbd5732e4)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x133836))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc5382f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xdb5af24a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121812)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1288a0)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844e899) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb8569236)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x107147) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124898)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc29833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f636c6985b)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2ec568ab)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe37a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x79072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3b472865)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc157b2f4)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2744d895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xdd5b3364)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x15a29416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x101153) (leaf 0x1ee3cc738e3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe7dc8250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346588d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844f891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x202384688a1)) (.fork (leaf 0x10f18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb6565234)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x20230440841)) (.fork (leaf 0x17a2b44682d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239454869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd5da4246)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa25449815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12781e)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x6a054)) (.fork (leaf 0x1c62cc51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbf57723a)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x19623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe6dc6250)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1b43282d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba56d236)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd95ab248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe3dc037e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdf5b724c)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0x105145) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c336)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb255d2b8)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe95cb252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a2334658c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x14227c4c821) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2b45288d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd4da2246)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f88e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x145683504))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x5b036)) (.fork (leaf 0x16629c51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11d80a)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c45782f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x142854))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe65c5250)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3446688d)) (.fork (leaf 0x1da1b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x20238460881)) (.fork (leaf 0x1822844e891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e639471863)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb956b236)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd85a9248)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de39c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x120890)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f636c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689288))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe35bf37c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11e88c)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12689c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e23a473869)) (.fork (leaf 0x110197) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd159b244)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb155b2b4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x129822)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da334658c5)) (.fork (leaf 0xe21b435865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844f821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11b806)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x101147) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622bc56891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe25bd24e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x73066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3a472865)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcf597242)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe75c7250)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10216d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea394718c5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbc5712e0)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3345686d)) (.fork (leaf 0x17627c4d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12581a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1622a452889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xcb58f240)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ba354668c5)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe45c1380)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10313d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc3d802fe)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021f43685d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xdfdb824c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d432835) (leaf 0x105603262))) (.fork (.fork (leaf 0x109145) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xea5cd252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22421c1c14b07810e06327825286ff1fa4445437d91262b94448437b8ba228821bcc49108b10dde47a88f9147d0dd624a89e9144d0db644d836c86e3238c46e8a3e86df0bac17682508417082c437836d913e09621b5c5d514410da63618367145e10bc20543678d922b3c36143658922124c3a74205944e28cc22c802b04090d8e07b80f904a90d764ea89c508c1082e515886b041621ba1acc64b0c9a289c2488a2e86ab0b9c172825086a73afc76742a18542346a1a8c2a11a310d3e1508d1686830a8468a433d8542344a13dc27b185d0cde13d8c2c866709ec615433184f630a2196c27b184d0a061408c2086530a0460f431b8502307218cc28118350c561408c18851f0a3c6014311851e3002186c28f17fd0c2e1478bfc86130a3c5fd430580162fca17ec29f17350bee14f8b9885f30a7c5cb42f7853e2e52179c29116f10a5e14b8b6885e30a5c5b3429985322d6a151c29916b10a365a582a3051a2cf2174c2a316710b8e50f857285bf287c28b42dd9436142216dc42b086a28bc164c6470d8d0b1e304860b147d0b0e51687db12de24f2160c7db12de200215cc25d0a92212429e42b79a5a1fac69742a19a1e0004688429b8eae1d643ad875d04b220c441a8a3e852b01e4038429396e22dcc043c555010e28aa147cbf704be2fe2140cc15182e05363298655144e0534517427f980a29cc603427b984609bc61240e397c62f845da8a6b176d037e5e580df1799002e0058bdd17962f3413c800b053a0a7c5ee80e317162e6c5d6800b053e0a445ee80e317be2f0c5e28bb5176e2ea45cc82b7171109e65cf8a691741038e5e68bcb1702298c5c1400b8572038c14f8b9d053a2e3c14d8b7f052e2dbc13f827b05020a3c149827900163b347658afe8017002c586427984f22c6a149c29316490a3e1478b3285030a045a1427b84f62d4a13fc29516c1038e14f829d05220a5c14c8bb117662e7c5d08b9b17162e345c08b8316f62da45ad80e3051a09fc59d8b3d166e2cac0638b2881c72d2c5a28b4701c60a8215cc29f053a0a445e38bc9176a2edc15a8bad17362e3415bcb7916e229745b942b5976e2ed45cf8a6717410a8e1518b2704b62ca2151c27f16550a862ef8a22853f2e441308b92853b0a4414d8b7c85230a7414f8291051a09fc5a68b4f168e2cec59e8b3716560314594429f85322d7214ec29716d50a6e14d8299052a2d7a14dc29716d90a665aa800316ad0a5e5b1825d16c90a5613d829116a109ee140827b16810a06147828116610a3e149828f16450a4e14982951d963b2457e429580162c2a149c27916310a4613d828d167d09ee140827b165d0a06147828116410a3e14782911d923b1c57d429180162c22147c279162d0a3613d827f165909ee140827b163d0a06140828d1d8e3b1457c428d80162c1a140c279162909fe13d8b1d04fe0a047618ec115e90a060058b0284ff09e4588427b84f609fc7628ec315ed09fe0058b0484f72c4c13cca1d161d002e50c8b0080130024555800a84ef0024554800a84eb0024553800a84e70024552800a84e3002454b800a800f0024545800a800b0014527800684df0014526800684c30014525800680070014524800680030004523800284bf0004522800284bb0004521800284b70004520800284b3287c50d8a3a84ab287450c8a3884a7286c50f8a3684a3286450e8a34849b002c50a80088493002c506800884832814005423f935e002a11ec9ab001508de485800a845b242400542299206002a113c7ff000d08963fe800684371fec00342198ff2001a105c7f7000d08263fa8006840f1fcc00342018fe2001a0fcc7ef000d07ce3f6800683d71f2400141d78f86000a0e8c7bb001506963dc800a83471edc00541a18cd2001a0cfc667000d067633280068337198c00341998cc2001a0cbc65f000d063e32e80068313196400341858cae001a0b7c62b000505b6311800282bf1884001415b8b16001a0acc589000d055e2c3800682ab161400341538b06001a0a8c581000d053e2be8006827715ec00341398af2001a09bc537000504d62998002826714bc00141258a5a001a090c52b000d04662948006822f149c00341158a4a001a089c523000d042e290800681cf147c00340e58a3a001a06ec51b000d032e2768002819313a400140c789ce000a062c4e50005030e00384e30009030600384e1000902f600384df000902ee00384dd0009029600384db0009028e00384d90009028600184d70001027e00184d30001027600184d10001026e00184cf0001026600184cd0001025e2648008812b13140044093894e0022048c441001101d621f800880df0dbc004406d85420012035c29f000901a614e800480cb0a6c002406385320012030c2950009017e12e800080bb096c000405784a6002202ac159000901460ab8004809f0554002404982a60012023c0a50009011605080048087027c0024041813a001201cc09b000900d604c800480630254002402f80de0002016c06d000100ae0358000805301a4000402780c20012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4131453b90de28aa1d3c3a7145914e612f811a862f0c5c515437384e20dca29bc26f0cd514d612e8070819b033451040d781ae2882067c0cf144103460688a2081ab0354510403384b600ca1d7c3af145914ce1d58a2c87530ea451643ad875a28b21e5c3cb145d0f261e48a2e878f0f1c51740678006019a204c4091461100e2018a30880b1014518453184be18b212bc00704ad0afe15f8a288817102c518452f927a28b2296c93f145914ae4a08a2c857b0af45144529926e28b2075c0eb144503a60748a228a4f116c519451b8be2288a265c25d0a790f762fa8a22861b17ac51142f98bde288a004c00909950a661eb83dd147909e6186827917d62fb45f18be101c60be413c8beb01c62f845f18bed0c022f345e88bbb05322e7c2ce8ba085f3288407f8a2317962f445dd8299173e16a45d042798a360be45e68bcb04f20be45e585290a36149c14c8bbd17460bdc272829305e20a8c27a82e9166a294c59b452985f22f2c28d8a21176e2eec293829884f32ed45dd82790531149e5cf80af1741117e6e8845f1ba5149615382ad04a102de05b80b504a1148e63286d318cd0e361c68a2c81df03bc51142c98d960b22290c36703121b3c12c451f916a22ec51f44f589ea2d2217cc2f917a90e8e1d18e968a3b0e8c74a451b85f22f5a149c29316e913962728b848a2f28ac3ef88ef10d50d1e51583470fbe21ca286ccb90ebe32ea284cdd11142374a283ccb90eca32ea281c8fb144513fe37081bd04b2001412a44fb99ea1eb467944ef998e332465c8cbb195a2a2465244358e92289a1fbca21019e299406643c5886a28a2182c14b07910bee44e8899147d0bce41f8843056b0de4519429f89f2207a14ec56d0bd50a461fb8a32851f194435f42818226048440e427f86462284515427b878a28ba06fc25b09dd036e424884504a502e66bf82d91b01002e13f84fb04f60a0414b8c13051e0bec179800b05220a7414f8bf317c22fd45cf82b501b62e845cf8be317c22dc45b980b90b5e288206dcb79171a037c5d08b9f17c62f845c08b8301b6176451140df97362e245cc8baf1786037c5ec42f385e62ea418280e3177d0bee18280e305f62f0c5ed800b17e913ee0b38c3c84ff314462784fb04fe310227dc297181e0ca419b831182ce30ea14bc31109f60be45ed829705f62f1227dcbf105f22f545e58bcd17de2f8c5368be085f30a5c5e08bbf056a0a661468ba4852f0a341798baa851b0be427d84ff052e0a6427a828c89ff0a4c5bb44fb89ca2e1a27ac4f514462d1c28a8b4489eb2d1402d8b4689e334040038d0289db34ec0028d3c89d735241578d4a88f7381c47e8e0488ef11dc5168e691332399a23bce67082e39a21d1c3a31d2611ec74843a3945a0e8c74984771d210e8e1d18a3289d33abc13b8eb085fb3adc0048eb885f70bcc5d782fd09ca0a745c542f385f613a414982f289d313945c4429396e20a4c510808516e5059e6188c3302ce28c215bca291a5e34b415b828b145d139e51386510f4a1d42272cb81011e2e0a271cbe117c6186c30a825889c3201447384f7103d0f6e72583db1c99137e092825889bb28b449e8ae3127d136e4348a2a837f06fc51e41898d7e0624361447788ee136623d8a2c89af288c2d381978f5217aa0c2c185032e1b0223dc9c308f628ca09dca230bde04ec26ac5fb04b1134e0e081c304a113462e98a20899f297c0f144cd841e04a40f244c9945a10541d343d187a20f4c12a44c78822106451e44c5905e20e412c44c194561f7c4708847137e12f2157ca31055e28a225fca2b10de2b8c438413b944617bc09d85ea897b21ac51544bb927228b225cc21104a912d630b8619147d12c64b8896d12d625bc12c86110c2628fa256ce4b12e63932253cac511b512960e8822d147d128e0ef8a5903c5105e20b8a30871f04ac1c7449f946210245488402893b28b41e9812b0759016e02d8a28892f187430f8a3e892b1bfc37e84939006094a242c64d04a50e8e7488e930746271c515447f8ece1d8451f445f916222ac12c445798d6320222accb9042a32ea229c7d310e1114644a8abb111d03c60788a22889f19bc3c1444b946210ac217444990e628aa222c9a50801110e09a816d04a51106518842d085d10fe31a862c88031004518441f9056107a16dc43305b510be2008a30885339ec1398e7c8847268c3f38a3f11522252210ce4b1c9a25fc4c08258883f17fc48640f381e6288a20ec2590fb221ca209c8fb06f903b65118a6101d90e5e1cb8a30811f023c2b78a22881f368c6dc440d9c2209c470943fb9d3a0fea203ca9308c10ff63a98a26873f0e7c75343fb873e3a921fcc96d12d628fa1fbc463150a11621fac963145d0fb61f685f084330864112881c87e707cc0fc881c87db2acc2f9426b84d61f8c51643eb82a609621f4c58d0a790f9e23c81c508bd0f3e37a862c879b28cc248838a8737278c1cd43c38d9a1b4451f43a59c960f5472643a39d22121474943a1915a28fa1cfcea104ea3a8a1cdc6510e910e662ca85cc872f267c201439582ae066412c43938fd628ba1c8c15904b10e3e1d58a8d07590e2e51981c507150e1e5108791070d0e363ef89bf1271082e1058a2a871711d423042c5858a28a2047c08f0ae2289a1c4c45d14650e1e51088e70b3617321c2c88b0402) (ReplayFast.packedGroup 6 0x14c4129468d8eba28fa344cdc91bbd1a1e092810b0d9101ce03985348d0b377c6f846838856102a144c28904c51a0671986779c86394a33ac27f04a919ce2d8847b073e147418883fb05f919b63ad82588cd7325c65646698a92132a1c8ca230ada22441c283910a35199e2a888748ccb1d6c2b2857e8243288427e88210c5a048455a84d08cc71514265419b8976066c29544f389e6037a330ca270c8a1d642c1465f8342063c2c1465d87ba2aec17c465b8fbe045e40f8117104d1076515820b06da154420e465986da09643ec85428caf28c420a849e8cab11e4293465394561f7c4e984bc8c8314044cb881e8c7315a426543958bf60e52319c5110d86046417c44d9944e19442b689e30869121e24384d88c5f28ac2a886088c5b048408b854a8c571e2c22740b1816202cc128462984a6188c06f46278c7a262c29441118c92160a087c111021e28f20f5c1cd039207aa312c4f701bd188e33d867904a5188633e84028c3f058c128461d89f2037a0a3c123028e14e2307ca2b0a92274c304460b829e055c28d443f8ce610fa304ca2b0fbe1812269c9111226094a08dc25109a6046a1f3c96f12e20962043c08714410d361f38a32835f074c0e78250832b06540d5c1ab035e0952159c59f09950ac61a688ef145507ae15882b304a1072e0e5812303b9075e0eb81eb0aad181651588e10979034651080d714b60342301ce2d1c7d0d067108dfd068117d66eb8de88b5f36b46e3458d9b5a37022c5cd851b3515de6ad8d6e89e3356c6ba44eb89e213aa28cccbf19a513fe65f8cd889f711dc65444f5992632a2276cc93195d0cb61968c8082cf059c62e433d988a317218cc16718ad0bc66228c56856f0adc27d8d86856f0adc2768d70856f0adc1788319067a349215bc2b71ab90bc627482f10b5e33aa274c4e50b1a3352272c4cf0b163302267c47709ea32aa23bc47709d2325223bc32d09ca320a196c315065a31b218ac167062a316214ac25d00260d5414a41678612059c623441f91d609c420f443d8db206dc27f43cf8cf2244c12f864d0c6e0f3a214ca030aed0ca6501851884fb10f413e428d851a0ca2151c28d17a20a8c2678be886130a34184847717a50e8e21483a28b6710a42d945b18b6216ca2f9ce491cb117c67238e588bdf392472b45ed9c8e395a2f5ce271c7117a67138e368bcf37d41a845e59b9e37922f0cdcd1bc9177e6e78de28bb737346f145d99b4636ea2eacda51b71174e6bd8d908ba335f46c945cf8666359a150ccdf0541173667082a08b9732dc66545c7996a332a2ddccb7199916e66458c9e8017002c63c4337801631da194cbd106110a36194828d174d0ca65d18bbc85fb3aa417e43119d523ab213cc27918c10ba613c8c5e801709e40058c62852f0ba462442798b720c4419b832904f20a5c60845b985d231322dbc2e918950bf675582fc873f3a7c1cf43a39d1e0e8a2d9ce8d07451476744851c8853399421445b19cc610a225ace61096911ee72f84b486a3380c1a8434f9c020d3a206cdff081a11ec705440d881a385a27dcd6d09db0adc6ac43339a560cca198cd2906610c6e693831a89d7348c18c42b7867a13ac2768d21056e34c2276c4ed1a7d13ae2758d4c854333c4150430b99de0c2a17bcced05ed13c667482f0867b16bc19e84f119ce13ec67b44f189e234122d7ccd10b1b32f42c5cca709eb3244274cc7f09cb31a4196cc55062b059c621430997ce0a8a0b3c4cf02ce0cb418a8c0917ca0c220b3c1671869133e5e7847797462ee2149cb3705250d4e59a829285fb0d4c17e84e91d690bf617e8ebc86a70d4c23b84e91d6511de17e8eba885310a473c84771cdd10a62148e82896b12d473b84771cd912d62148e8086a30d4423d8e0e86a3103470d434f869e11ec706434f881a38621a0c34108f638221a0c40d1c290cce1998341056e34e21a0c4ed1a8d0cce2758d5486630cc419982b71a6d0cce2768d44866313ac6a9431b86360cc415b8d34866313b46a1431b89d6354218cc31906360adc699431b89da350218cc4eb1a9d0a86150831909f633fa18cc4f11a190c2e1a8830b09f633f2185c4f11a150bde1a782f709f633ea17bc4f11a110bc61a082f109f633e2178c4f11a0d0ba6174833304f2303418d42e982ce30e2151c2a306620c641858c0a8547059c61b429385ee139414982f105460ba427a44b19ce20f1473943619202288c1b08a2888472684211411b84be05a40a2811a868f0d0c1a3407184ba01dc038446384ba02a4046807088c3083c09484cf0999111e519847308c510fe12f843e871f28b41e9838e884f25ac4b684b509610fa612e83e885830014160437986f228ca1ebc6d9036e2f8c5f086070c0213fc0848a208757109c13983d7059a111a15cc5ab0dee0ae21b5ca210b9e2adc1b5406d945a019403683aa88bb28cc2308a9508b903b607680f0814f0984053458988c228ca2c3c459146516162318a3287830f0451745838ea2289a2c0c74d144d15fe3a78a268afb1d2c513457b800e1ef2189c313145515e600087cc8aeb09cc4d84573927628b22b8c95f145d15be4b38a2e8abb2584517427584ea27ca2acc0051001155e4ae8a2e89872594517427784ee130a069c0d3144115562e68a208a97173c510454390e228aa29ec86d14550b8e04782e284c7))) (q (ReplayFast.packedGroup 6 0x28bc2488304852b003414a41bd90a206f21c9ce4b1c9a0f6c1c943d587e20f523dbc7b7145509b60c68a1904d90cf6275833c90531bcc41445058a0a289a423c553108b1f7c4e98874907337c41a7455d945e25bc3f3855c9063081c12c43e98a8e0fa2414c5490fe916761ad833a815f02bc2ce8a2090371f7c3204819944603bc52a80f0902b16dc2f44813895a28ba16bc5f505ae28f23dec3150f7e115c0d98c52864f0c9c2848a2a806b288c0778a5701e500c6018803503c110366ed80478f7a37b4206404593063932021c043008e078201cc039008a078238bc6cf0e2d204637f86fd04a5203e010801f003212e434f43279ba20c9c6e941018042007c5f18be102120404510860114451a166e48685069d20361d28421145d0b5e6bf82d71b0117d66c08d7f05a628a216bc2d714510d062fa83409017202c6c04493900a124a403c0ff0c2a28822bfc57f159a1602400c6f30ad6198a3ffc5950a8a1bcc3fa40d581aa2882020c1dd0082078a3feca27194614343fdccad198519ce5108bb70ce51a063dd86808ff3394c23d473d8e7a28aa34fc3630d3d12e610784b887370e6c51347f7909a214412947f590a215ac265476f997232ec283876f147d0a6607d80fd05320d8a277ccc909de328c65647f387ce130a1f6c3ed14450f8615186a304b10e4e1f08a3c85170a2c1c947c7815202ac12843d587aa0fbc517825512fe1f1a3f8c7bb1c65130604184c08fdf153c12c43e387c625cc51747ed8b5a16ac12947eb8106021430240eb81d2299407547e5811e222a3f1c8e911c20c5a3f0c1310a5109c61388a3e8fa31e9c21a47cf945e15bc567855c8f9b013407640878f1a154c2aa4085810a021a3e5c775000609523e4c04d01e1114e51588e108a51f1e00182588f8b1fa42bc47af82461cee11881dc847308e40ee470d91d2238418945a9900615e21c3ca210a020e1a2d0c9df13b628bc0a48a26825704ac1e983b0815f02bc2d48a228437209c08b821b04b106f62d08638836f319463381b7037a095226ac5f909a901260ee804903c11bb607d80fd1479047e08f813f0a71116e519847308b51a5651984790b1216140e4835485170a2c514467381c60c243b08bca8a7b11e418944b194561cec29e435389620d4c38644b1945a0d4c72285f30f5e19ca196c58f0f050c662588c5314421bb45db831908ae1e1c19645e786a619ca2dbc6950bcd0d0670e86950681103634a840c89d712c42db44e58d2613aa18dc69306350a4e258829309ca3362198c6930661173e34985ce85d312c4174429789620a5a0b3c2930962059a13cc4b104f113ee258829309f5133e2588293099d0ade14984b10d260adc6cd47c3852612c418c44e989620a4c27447c1852612c42728cd28f7f12c4149832c862b12c41498314861312c4149830881c712c414980e288ef12c41498477195d16e600585b88b630d4c2d843a386a60e8a2d9c3530b6512d61a984b488f70d4c23d45eb9c3a17aa2f4ce1d0bd10d3e34a834e86a31a546fb83508f7b387471147bb9c3a3892135ca21015a0cfc069418d8fc209ac5154149829214e2013c18d004e064a3dcc455198d04ee51180bb0a2204ea0ebc6fd0dfe1e94517865103ae094c31180cb051d035606a8a5101a51ede29e8adf0a751ed651180ad01dd05ae518843302d610ba39ec8e50e791ece65c8223197518065f1860117c11ebe7298e55095a38f472047a39c961dd472647a19c9639344c1898706ed1e76041808509791e6e03e821103c91c1624187048f3335ac6c787979ae61e4e6ab8d5e8d2f362c6ab85768a0b15f456b8434866f25cc1f28a2e801712c419b800b18a606ca005c2e9001512c66028131180d0d4e2588a3085270a4c3768a210a0a0d4a349c6930d2e28aa34acdfb1bf21a544798a208cb3196451545a58b4a144c30e47878a4631021e0c42b0781012e01d8415025e063201bc04b006e00ca3bac98b131209623b3c349069628f2313c6271459037e2d2851301bd1d865f180ff17c1081e10384c28ea728b43ed8827044a14a23a8c34306751d3e2d085a504a519963328a268e9b014c3a4474b93be27a42c24749807600ca3a3c8e90686236a3a1c0c7018a0c3239fc51b01ca0c322fec5fd0bfe28fa39ec55309791cee55b84488e73288c2fc85610a35159e2b383e8882f266420b8a2c8e6f099c39b42099042082440f4737850e098a103c2070aad1cd620a840280a3014412a472d8ada1d52393c2cf04a91c6e24884648e2f1b2c12c47118ada222a386ce450be619cc383ce531caa0e9471d8e408e0b020c35242a399721da465d428d9b8a376a071c28d01c60a8a376c353007e0a4a375cd5f1ae51ba663286e918cd1b9e725898b1c9906ce63281b318cd1b961b6845106fa1f9c2b182588793191c261819f0d8d09ee517827b151e0f22369c89f0ac6224235bce2f1c811a4614786510d211ace63286e118cd1abe6478c968d5b289c32286c7033a0ff2354ca270c8a160c0ce86c68d4f053c12c46a5825e0772351ccb90eda32ea350c12f07590aae224815509790a9615582a504a11a7e04580a68d33319436c8c668d2f34741358d1e8d2b37e41588dfa8d2734743f08d1e8d23039c363468d8eae1a32088c63d12e214a2086ca270eb20442084cbe317c2042408682548d1f) (q (ReplayFast.packedGroup 6 0x47609e811c932b256c3f7c4b10fdd264628882588db31b6437082588293048c0a443dd9972087c65d413b89aa04ec2888abb07b91b0e0918538822b263c26880dd022a1b0a4c7c0e502321b0a32aca3305c219524c5c26104b126261b6887493071b7c2ba497792ee25f451f497b8b3213dc2aa4979851209424bac69104b1147626c8a2e87f714741fd493f91ca20ec2c8493d9466119c2458588924b119c2368a3c8f7b121c4e983a68b23164447d88da8f731ee449245d5927a24fc2ea4353927e0d4a057c7b9015e1ef2150c93d127e0a8218cc0af0f720c622f3c93f0bcd162e49e858a852702bc3dc82928bb324f42ec440f927a103a0b3c0af02cd13ee05787b909f5133e05787b9099d1f0e05787c289d302bc3dc84e88f8302bc3dc87c08f7f02bc3dc87be862b02bc18a40e3815e038a22bc7b908ad11de3dc80af08ed16e63dc85b880171ee40058c8b19410e7e49f839e87f724fc1fd4967927a367a4b2c7b9190d258e3dc8c8492c324f46d0495f91da194a1d8c12f08ea0ec24aeca330b0a2a1c2934485890a0fd24adca2f0c8e25c41fa466d8eb219b23bac12f08ea0e9a15bc7b9127a02bc6b582b687c71154651416f87c609843ba416d945628b43ef816d04a6036c09a860882db05b40b784ba92b324143154957800e28f24a1ccc5191e13d227fc4ff05ed0e76243839d0fbe14aa4a0c7df120104fe09f811d823a14e2477c12f11dd24fe49f8a2f1d32279474d493f9d32126474d493d9b2a214c6cb493b996613ba111c14d0932256413d421f8446087c12a4939945620ec472853a8f7331ec0e38c7c8e07289c6528cb10f71071e38181c7144d24de51984b305c2116a417cd7f105e360247fc8ed11fd24d63f88e42920f27f44838a3292630dc42244927945a25bc295461f82ca187a112c51909c907e60fc82250f9d18961578624924b02bc0db81010f7924866478455192e1fea48fc47503c5246e23a86a0844f080411387ce923308c43cd488f815e288c5e68761062922364478aed1119245e20b84048af3094c3fb857885c71144171888e8ce702bc5118bcb0c020c52184c0af061219ca057cb9f015e2e8248acc99195a2362486c69f1aed136e51588ed0aa6136a485c47308b62a1c2c245a9909a16a2483c9070f9e030451780bb07ce28b44bf847514621a82484c85308b51a8651684150d41241e3f38a2e920b1bd437b825286130c2407186011799240e27b880511ce2092480ca2b11c21122159c805056523fe27b882491fb1bb408782f887eb0fd457284c291e705940b1836e89b3289c3d884d890b300fc41246db944203e447946938b3218922bdc2f71986335a185c6db0af50bde34982f685431a4c2dd8cb30542331c2e78cdb0ba60c2c207869f0bb635dc40a8d8d0bda368442c85e689cb1a4c27248f98d260c2a2e6c6930b9917ce34982a0856f1a4c15b43539c7628bc1998e4306a617cc71785e71c5612b4729446f88de09da479ca21007a034224ac80509291a0651088ed0a0215522eacd5f1af223c42e88da10baa36d42ed8dc9102a377c2f688390d02179a478cd790f311abe66384ef0a1a1aba477c48303b90f8e1f1833704a9165e289859691d70dd4248857091c7191c36a86c6918b232c57888c48d5b289c3568abd0d51237651387a51022094c32583fc8ddf31943778c6691b3115466147cb866e1f2a468c47104ed232e42f885b0a51231642f885b0975155e517855715e215c2460c6f10f4a2b1431548b991f6224a452c7b10ca21d521eace4b1c9a26041ea48979afe360405c87268d0728c43418a7b08951b2636486c700b60f1415e48938e9e094c40288da910f02ec06086588fdf1fbc5154885800a09623e5c3e30f95220e1b6884b0aca0df2439c56906191fbe3f7820a901f01f440744b19456226c25843c1878228ba438c213041a28f230bc08b006910e66bf84c51b010e0e517843907051846308861708411a4e672823519c509e6349827910de316a13cc27918e521be6328c671502314a1eace4b07aa39322cbc5970c4921b6516863f0fbe18362948af10975181e303860d04b105260e0814890d72a0c0ed4869878a10ac26147e38ada1cfa19dc33b068a0cfc51e46fb91c223a43f180690625116637886f90df6289c519849105c212cc22c4383945e12441c14865900a13ca42eca3306aa1952055c165015514b6516857315c214b22cfc59f0b46094a0d8c1b1035a28f2053c5470995010e4458ae9111900e612a84b9010200c601c80430062029a42ccdb51ca637247218ddf10721fc242bcc41067a31bc63881b30a2b314c17843a1914a0e8202dc51500b6288a42ac08303b912c63ee84b090970db412c87e71129211e3ea86408bf328842a785f909a11eee52f81e48bd732e410f8cba8903120413b45cb939609d22ddc5cb0b7632e465d8cb1194a2a2465141518a9605442aa45e99afe20dc6c045b78b6e17aa1a8c3510bd50c6e1a885e885ef0bdc18d42e985d231ca349c27918e917ae3dd85ea86671eec71a433186621a4c1998d688e9b0cc46b2469f8662358a1a7cdf3069d12664f48499144d19c651588e10fa6200c10d84528b4b008434f43c9879228ba1edc8ed108d0cb63d4832c856719c42d2413b814a04ea055c0ab0e99057637b85490565051e0ae8146860b) (ReplayFast.packedGroup 6 0x37244b28a13017227bc16b822b14b11a1e05388c915390dae5178803144e269424a87a50ca2278c31186a6858728bc510854f0a8e188c269825302bf28bc3268a210fbe057c161892d09fa0a04298881d06d61ddc3434aa5846a2a62551c6470aad2a865178a270a0a278c32888890aad1f5e2d685ab0fda134c3eb87c4953f18c429846a78d221a9a54eca2f13c61e9432888830aae1a443f486229537134c40886a68623121c4df852685fb0c4417e4a998de21e943c14a979c522452547c7e70aad2a36513845518820a5c13c8c8f193632946588cc7199e287239cca2311f61ce2330c3fd157a19823fec7fd13a1181e5f1860717c12a2e36a86d7147d26b651088ed09ee021a081c22505461ecc4d68be317c2138c081800507b90cb63c6832c9513038c1784a859b1a258a50fcdbd0b1928661b782b49403287c5008cc308ae001450c4a83944a36c2540c4790106078253ec46b0dd926ae5f1810f17c1122624489aa94ef355c52e4a4798a631045098a5d105e27bc5234a75991e325c2768a1e94e7372c6ef41bb98ca06ec6334a5d89e2259c6b58576948f27a42678224942b323c267822507c61f02507c8e11202164e55c8542836b06d412b40a78b26029a4d6cc41044a1f04351897b942a31923e5ce4b0f9639324b0cc650db2319a2e6c63d0a6d0cc62e683308be717cc19845cf8b9a173a1cfc5f30b9d0c461cf83108bb325842ec496592c236da4b1c9611b690ba6174896484f309e44b248f999ba23e24afcc7112c5245648a8a2686d3105c1b4462594ba28ca2ccc5990c49250e4bd8a20918b26b4519439d882e0e72443c0c3110d1c264628a2c8b2f19ec2cb45a5803e1692255c1c70e1109de25582769237257c5154693900a1a4a1fac3f5145d1bf648d8a2c887f1bf4489864f087d0b7e02d82de8a33291c4a144e58a3213924d2ca270dfe15ac3d2839a922b329438189150f9b336c66b88f9141d0aee51180f90f990a963cf88e28507288c1ad80ad1466074c0e78a8706de0a94128858511c2098c243841d05760a0c13789a494e3144417c450f839a01dc0ee44f38a1e13ca51dc07708c504265f18be114760422537c0ff01d9145e24384750a2e28b205bc0b701d1282e27a8a0a92ef25dc72647d1944e15b43e84a6d93c6193c396415f945e0fd40af84dc858728b45368a2f04b20f9c161815f07e929b651789710c860fd2535c4750a4d29a66ef8dbd1b91299e14182628cd315ac33447c18f821392531c8110735141651389e30f4a141252fccc309fd291e523891492530db41f3854f10e915666de8dc4890b28bc25f89290a8e121217bc36d07ce156412c413b818a1afa05dca23017604ea149c29305ed021e0438a2094bb11cc1aa895c94b711d42934739944615b451789e30e72146c39f83e707ea15bc32487e709a929662308479007126263ef895b131126be4d788868d4b11d43524a578bb629566e488151bbe294e41c8a519c7628bc5168e29095a19da527c36d07b5293644f85429497115c27649a9817a26a228cc4fb08aa1462495c5130d7d055e0ab84d0925324a449547dd8ad20fb22acc7e70fba1562524ca2713c615b43d885058ca21412146c28d069d06460c98a510321215e42b896292cf362c4b34a259abe2892523ca4119850f5e5f1810317c10ebe22b83d718cd0ea651683af14e20ea220dc48708e612f213bc41b08da0d1411d8276937b2f8408289bc948b09bc44b4a439aae0a82520c50d19490f5e62083d6942f285c2724a3b800a181a51ccbb5144231045118bcb0c0202ba51bc24701d1236646c8a26946b0ccc7214a17940a14623dccbb51882285c22b80050f71044e0898554944b35cc5094a1f9286115466143d788ae02bc1eb8c64943b336c47c491f825e247a50dcc6f12c5286635983e0942f2ed45108c4108ae02bc34c84e2942b10f46334a139b12259a163c2c707cd28460e481cd04a1283e34f82f70ba9283601f881e827b1bfc09e4a0b89fe1752504c815107219da0efc1df14de0782503c4571931281622b84f4940735fc6c085e9106628fa500c9431986115c3d981b693f335846b949f789ea08924f9cdc513e336244b38db080eb01d4048819293df35fc1678d808acf159c4b349ed8d2220c24f5c3dd000a0f824f4cc6518ce06dc13086d8928732644a149e1800a138a353c6a7145d277617b8c9919ae250e65187fd195a250a4eacdc50819274666b82f6938f115c64c8cac938712e40f349c1976a28845118bcb0c0213ea4dec1071479234611988d089d313a42724831879220c233bc5ed0fe219dc2f3492b925611224ddc4fd104105be725816f1c9921962878864936727444e68a3e82bb15a40ae49b19aae0ada3bac775145926be55c841c935b122c4d5c46b0b11162e2bb858a84031f4c3e241f3840207cc22449a981460db42b18412934f227c3db40eb81d6288a4d2c36301d9242e51982e1121525fe51787e712fd148616482590a2214824bfc97f0ae111463f38450814f1bfc05349a3945e191c4c083f4933f121c2c4469798a61a5a089c11306f5029e2b580a6933b08d43c146978f861a5a4cdc36d0a9e12fa4c1c89906da0bec1fc88351305257e2a9895e9333072436146a78d52139c10386a708691a5e22b8787015d159e6b58d611ae61a5a09ec5470acd)))) (q (q (ReplayFast.packedGroup 6 0x298a1d8ca31085628a2161c47114f90a2655e83fc8407058c361408793fe021c10182891442246c170847913fa2572144c2031442021c48d8a31078a27fc1448a31085628a2144c9fd0caa07ac51489fd11c204141d8420393fe28c404382c3092e0f145148a91038a080c4fe8654840727f43ef88e114420d4c6d385091b7a35ac514845518820a5c13c8c5318b62ed418482f112be32746478c97196613bc00585bb1cb63a1c05b8ca5124223e4198820311e6195c7148d570d3e35dc2e8840f0bb607f46af87991ae6258c6e48ddf063629441a78ddb1b8a36c450986a7105e258422b84f5199e0892101cc41052e09e46298c5b06120bc44af8c9d192e32cc277800b0b7623e41988e871b4e14246de8d6b08aa07143ef8527062211d415584b11c52258422b84f509fe1d346bb85d10f32103c4b185db1b92377c18d8a51069e376c6e28db10d4e333c11241fd999e274205bca2f11c21f7c3d28651014e278c2ab87e90c461afc34884d100b6032c2cb81251446127c1ad816311e60a4414481fd040602da268c4d31022094c1fa8995125a14c224bc42b14510b0e0438a21146223841e289ff145210ac54889fd05860ec41618a31145210ac0438a21078a27fc24b43b185c2289c51786510f4a1f7c32a83b10522071c0e681c913ce155c21a84e70512053c12883e704b6130c4d284d2892f28a45178a270f4a23843ef836b134a188c1a98a2f144e19444f185570fce1b1c348883104b2134c356819d024a071c2be849f10ce23cc1888448890b0f9c26984c287631e9427e86910c42105c40f43538a9e2932161ca3114520f142158105900a121451740879442166c4708a31010e129c08283db135a28a42158a2f079e0dac43e82b904a508ae32886910d8e2a2c12c41039946289c6478c5318822ed418482f1020628820a4cbe3092e2f82092c41709c104160928a21010e27f447084a71bce166c51883c513fe36f449f8a2914462f342188a91029228bc1b58455038a28a4510859b11c21f7c46283b1090e16241ba831118820a5c13c8c5318b62ed418482f112be32746478c97196613bc00585bb0f7229d447c83311ad614245178e871cb6288408285091442238405e80c10a9e227c27184bf10c208aa082c10502ca058c667885d13a2369c3a68d770ba21e6420789630bb637246ef883906a20d4c5288047124624bc6ed895b07ea1f3c6e286510fce36c4652896109c60b0a082ca290a12127c1158be317c2041408384c687630ec40b28a7b02c6188442e89410c1221ec43c85470aae191c32687ef09e6094a1d8c3b1145e195c24f841709c2045c1f3852b09a6151c43a836d10f621e455143b18a9e227c43a436b92220802161c4e90d4d08ae620829704f2314c62d8bb506120bc44af8c9d191e325c65984ef001616ec3dc8a7511f20cc46b58a291cb6195c7148d570d3e35dc66785d113a2357c3cc8d730bb2291c2ed815f92ca29520a4ca2f1442289c4d287a513c619442ab87e70fd22224311839b0afa1a4436388110ef6067427b815104b10496518842b145104560b18148810f28842cd88e114620f144028803145210ac517811507b60f3c043825309fa219c15c4115946228a4218842b078a27fc620829704f2314c62d8bb506120bc44af8c9d191e325c65984ef145e201400585bb14421f7c0af81150456323c64b8cb309de28bc5148803100a0abc72d88e10fbe153c2a388630c46134c1298da70c9a049453d8ccf143a17cc6678a2f095a38ec6f3850913fa226c4ad83f51d0e25843438dbd12e6115c1d88e291aae2452115c60508f227f4268816502c61a5442e8355150e15541b5415f945e28a44018805055e288447087df110228bc40282af11c21f7c4df8ccf143a17cc115816514f6058c310815f0a861a5442e8a87090908ae4708a210b360abc4028803145226fc6e98d6b1cb61f7c32b8403082e10646ab869f1aee1744161822b0a8522064a0887508f2153c2a3862309a6094c12f864d024a05941aa836a90cf28bc1b6887f11022a8a430c16502c60d5242fc9650bb2295a3bbc81514a5040e3dc84f502051a9e6b08d5714b915564d284d289a328a41578a210b36310414b8c5318b62ed418482f112be396c47087df0cae100c20b84191aae1344620829704f232746478c97196613bc00585bb0b9e1f7c3028a2f1ad62014470850913fa262426980a7151a1a7c6bb85d1045504566b58805055e379c510859b1cb623844df886110be3a1c6d386a714f618846678a1d1b7a17cc284889f1136258422b8a7513a21d346bb85d10f32103c4b185db1b92377c41c835114a20ec449189a306da13f408a87790aa91a9e42f8a291cb628843ef8657080638a420b8d570b9e13444308da7137e3a1c6478a2f095a38ec284889f1136258422b8a7511f21a7c1b6895b09a6029c4d28dbd194a115450544d1944213f414084d086d727f44ae836a824b195c20184170a560f9c27e881d021604943624485934a134c1b5415f945e200c4028a210a8e094c326886709a6153c2cd88e1090a0fd4497815e845738a46678e87145e35ac51488051bce1a9c26980a7134a32940e288c5124236f411546a79c52333c7438d6b1452379c4ad836b038a23146de8687194a2484115c9d11abe1e646b985d90bb6205452888391bbe) (q (ReplayFast.packedGroup 6 0x28a41188479038a020c0ee813103be23bc1a18a2f11c21f7c1e28425086202dc4df890f071a14b44ad841711a221c4037831f0972000c01e8929019902de0e28654806728a44fe8a31010e04f44ff810507fe28bc1068a230f52169c47d8a91038a23843ef83c5016e02143f58543090e0c4422e88f30672127c20b8033038a0842019c36f007600cc02d84d705f20a0443340b793fe04140e288c51462021c1ff8a2f027a083451187a90b4e23ec5488431084a23843ef83c502be121c23a847112820aac4d5889b12c236f4620829704f2323c64d8c5318b62f2c07182f112be325c65984ef001616ec22b8a7511f20cc47148e871b4e142472d8ccf13a21d341358c531882038c178845708aa323c1128a1509ea2edc05b8ca484d735846bc88f10ba217644b185db1b92377c18d8a51069e376c6e286a71b61057e0e288c5046225740af88f306560ce401d849f0066036420c8530841b2a442188425038a08c43ef80ad01560d6c13589bf0fd60c2c23582c3089a0cec106824303ca095c0b8843c84d70d6c54880ab015a10c421281c504621f7c462826b11e60c44293833b0fd60b0c1068243054109ae0e287df093e195c20b841904d61fac243831108ba08441b7426b838a2314376835b046223843ef815f090e250430488a10e1204c40f28871067e09ac1b985bf05a6207221ec17f093d0c2e0e287af03be0dbc106821306750a860f2817104ad0846091899903de128a0afc1c50f5e0dbc4ae413d820a071451883ff010e27fc6f38a291ad62a4409e808308f21ebc4fe854f18a631045e580e305e2288c2848a2f1b7a26a4620829704f2323c64d8c5b12be325c65984ef1d0e08c4230808303be084444b88ef1c521ebc00585bb08aa396c42e858902ca07d424f8ca5151a10f449083311aae115c2e9869f09ea35dc27f8d8d1abe17646b9815e827b28a41508a2307fe28bc4d48dbd18820a5c13c8c8f1936314c62d8bcb01c60bc44af8c97196613bc47d8da71bce142400585bb020a28c472d84ad1c76021c47087df078a27fc548813d14f6188466789fd0f52129c50e8d6b1d0e200c19889fb13ea1554620829704f2323c64d8c5318b6257c64b8cb309de002c2dd8a1d066228bc4fe8e871ad618846d38de70a12071411884ad1c7623843ef8487139216b42c4808506ea150c443889912c208ac22b8d5706162a5a2aac7eb128216b444d889d113211d44b0822b1c52115c6ab8914827b10c42128a2311f6379c0e288e1078a27f425388051d0e288c3d485a7145e26a46de8c41052e09e46478c9b18b62f2c07182f112be325c65984ef0a12002c2dd84551cb612b471d849f0cae231420c843d1c5226ac6ab84570b9e29d447c869f0baa13fc26784f5176e329409e84d30e71057e2ed8a1302bd153e23c81c501560d5429342a187fe28bc4ff89fd1d0e28a46b58105010e333c6d38de70a12310414b8279191e326c22a81c50462396c2568e3b18a6316c47087df001636f42b78dbd07fe28bc4ff8a3113fa3a1c5148d6b020a021c6678da71bce1424620829704f2323c64d8455038a08c472d84ad1c76314c62d88e10fbe0f1400584870aaa05940b1858906ea0a846de8da70a12310414b8279191e326c22a81c5046212b40058261113e0d4c4d484bf176e021444784cd03ba257c44b812f192e153a150c5ad010a01f403b888704a225840008a1b192e355c1858e2907ea0a822b7c7eb12820aac26688a11136203c4b088971436325c2b785ad08ea38a46ab82a08adf36f47438105199e369c2848c41052e09e46478c9b08aa0ffc72d8a2f095a38ec4ff800b0aaa11d42a743f5948a10e2185c7df11c2150c4e781c5145e248c499892f123e256c1fa856f042a196410d864d10fe0a0440287ed04a627ec26589830efe1dec18545ad98820a5c13c8c8f193611540e28231001613340ee81df02e204bc1088c651c52225c6ab8a1b192e0a822aaca31086210940828087199e1d846208297038a0ffc5178e3b18a6316c4ff8dbd1d0e369c2848c41052e09e46478c9b08aa08c472d84ad11c21f7c005849f0cae162420c8e291aae1554620829704f2002c6478c9b0b760e7c6de8da70a1212b444f8353135212fc5db8bcd111e0214057895f03be07d448a4555887a286c64b82a10bea10e4438826f03c201f444b443d84623194633817f0f3610f22a7ce29148511be0e9846287ff28c42158a28847708ec23743b1944e19143ac866084c713cc1f341f3893e195c20b81110435072e44f8666820b0ec45178a271462021c0e589fd0f4a194447087df078a27fc082816514f6058c1ff88f30c420a4434886c713ce155c1458263016209440e6807110ba0c4404782ab03e6153a082ca31076227fc082454f8afa067412c453180b623f2082c3c5020a28bc47087df1452127c20b881f022e0dac51387a5145e19444d289e30c460a3c0628a9a89a30fe451f898d0a5d125e3d2867b0a260a3a1f5c6230d1d072e1d88a31010e08c41e289ff07d6020c23c8a2f144e27f43d2865111c204144f18497094e155c12d8aa111120e6c0e381cb10b90fae51883b1078a0fac2d6849687d7289c3d28a2f0ca2238408289e3092e129c2ab867b09e622243f388790d8e15f425f819d07d5125e51387a5145e1944470810513c6129c1b585571112) (ReplayFast.packedGroup 6 0x28b413384c8878f28bc1e58a79078d120620c848084d309a41d441979ba60c9c33a40519446144c2d18196804f009c028454b9462187c495437b8f1a152c1bd84fd0a9a0f9a4b6c9fd1465253e03c846e926727fc20549318102077a497ce531c861fc441c892d8ab23782495c417080522e6292844a8fab229c4578a3e813b027404c809b11711f163ea87c4925314246d449278a32274248ac08501060e1a47ecddd008d23c647d837e85970b2c4384855810a01221b5c0830f5e05020d5c23110a901fe03f80d4828314941b54089828206aa039c08900e523be17d8930917f19341f5482d846212e4018812909451326516812f099120ae4ff89fd12b90a6e416882b05351abe64b870319661aba30ec2530e9e187228cc30909d6316c50d8c9908ee1464149469b8a02265c34d485f9c52217a447c34303e5222637b84ca910b11e44ff89fd0b11220633e842e834b069451f487f88221012439c5fd0a9521b61578824846f133c11b47c1994a1f02435c9771c95219e511808d146d1c9e03b872690c7288c5e687610f852126518842d081120c62af84ca905f28a415f8a910589183e51588490c1d012e118804a89ff2edc5108a23179a1d8450a43e3991e289c652845513ed0a4e18484eb18b6286c178845714ea323c267829307c613fa3a1c743145920b6346882d053520664cb843c80c7018c15f428581ee0d8c16c8285057d205e03b80d68e77151c340412d825a00c2393c12f0e750b6616c8726872323ec1c8476b838a328a353c40f0bb519fe3b58258897728b431a89130975140e508885c87231cfc1c842d189720b4443841ab82c206ac0d4436b815609420c7c0590a05036e06d8104828f20ec47d861681d727fc07581468317284c35389ef01720f74112414782c2195a08dc83b139222744a040eb93fe205c562818f10320ab4153883b10360d8447d8147145a0abc1b587fb144222fc4cb843d0fbe0a7c3458a2300b210cc0b0867f0812062c07588110f4a1e0a075ca27048e046c01580ea9053123c1af8008903327fc219842f02c1051e40b818f107620a440d82af145a1fec47d8a2106c228bc4fe8a3313fe197c2448a2300b20a9c2198161028e102429287c708321044015881901d2093c376482993fe28bc341481f8dce266c3d1418f902e27f44ff818f13fe10cc2178160831f28b43ef82af1466197c1488527062211e40c7481b855e23842534239846a08e240bc2a913fe10cc21781608ff723b440d445186da114412c474393a61d0a3ebca2710221f423e7c28504a91f362b68a268e8728b44cb886c806312e4018825483ef07bc0fb81e2847321ac11c429f900a0a7a39cc5cf0f99076e02781da8e6720ec0e545ab8b5620a22c9ca210aa60e1a110c41d06da164a10ec221043a0952392c1c9028d068672d847a831f28b44cb88e110760dd422484bd020a129c43e863b0e1214a451781a1031e12442c0c57d0b022b6c5134045808a392a038c1cd00e11a3e24986408d0f071c3c1403180fa00c2333c5691115036e575884901b6124c14f42c792d625b4163466180b60164186465f83920734292462f861e0c04293461791c2124c46d45fb992e1fec4e845f5867a148c50d45d58f4e0a72032ca2301ee185a030c06100ca0afa096c20f025905a6219816b085e05a4128412d825a128a2d6ccc311f1087e3b48885043d167e5168971033213722b7ca2109fa17ec2a54561808209521e2c3c51461136e57484da8aab36342ec454f976a28845118bcb13821804298c2250a1a2852277ca1509f6143411244c38fbe1dd2231ca03000e0b5a226c417087b1f7c40f431f90760c7a103ca27145e194434884350b06053c10343ff8d460ff63d9897a87c32b1455243af912e098421c438d991e328c513895f0cd628021b9c36d0dbe0bea18fca3105a627f451942078986081c32f8258863b288c5e6810286170f8400183dc85f315841fe42f794462f2c1d742d3806628b420a877485431e342cd8a988507121c4e2895c8503289c3d286f1076109ae4de8be2847f274c09e423789fe290414942118f5219e4311859f10e504f62a889a6820b0aac10d84488177029405d40b79bb60d3a043c98d12d614aa019ca31006610cc5144033945200cc1ff89ff1462021c082813d078a2a4405b834305c207cc51187a90b4e28bc1e789d311c21f7c0e588fb02ba124c1b5862304a627f44fd89f510ca037c289815f12160f9c3a1818905f20d9c43382f704b208dc0e8823f108a205c4938753147e253c39285ca816f28c401983ff13fe021c082813d11c2194c0428a2f079e183c24989d30c5e1f7c5078a91078a0dac3eb862304a6096c432841d07ce256c323890f016e058c479815f14460a0c2c3846312f223aa0f9c0ad0b39057e3d4892a827b28a44ff8a31010e04141ff813d006502de4e988e10fbe07cc05b8637092504f6517813d13fa2a4423c895d05ca0b9c30f8479038a16244e987df0fd608c41e7815f1446153c091820d133104f654888e1078a194c399813c841b07bc0f3415f91c2057447d8493094d04f647086530c1e1f7c50789d3145e02dc53d8621079e124c1b584a70fae094c43c84f3083a191c43d8556816f127c32b84170e1101be3a68d7680670ffc0828087146227fc09e803306860b840418479063a))) (q (q (ReplayFast.packedGroup 6 0xe846328c670dc61b743598699106225e42b1856d04b225ec5138005101e07140188a590faa19d21d0c5f70bc628a40b88683145e136420981c5074224644bd45e398ca319c37186dd0bc628a42258a2f09b2104c1d087d5101e25ea34bca1b18b6314c2414675890e14ea2f5c77b03791746629852314e106463578a1c8123131c51e8409012206421c4c83b10a628ac23c8388856b06bc15a419f814613f40cf881d02161b0201cc019004200e22bcc69709e90e363c48795147d0dee3f48578863319d40cb42f793be3742151c4750b1106562e88d6b1aed0076620831914462f2c0718857067a1d1451c87a9003a0bdc518401d991e071464b8ccf144e328c65689d1071a330c17882a30bd6314c08480af176e163c5188161032a007405d837a8697192c3eb42f786322f2c07188570e8a288c62082f713fe058446c8a2885ef314c53e82f105ee115c5db8c670b1e1a7447d834a8d3b288c0e3869d06590c6618c8a3113fe058446c8a288ed7331c3b58cb086332a445e680e310ae1d1453c8c4118a629f417884570f7225e434c86b30ec20c6451487a51462166c1bd89ff0f1a28bc32881c70156284415383d9152e28b4547ca2f13c62a3c51d4a97946210543108a98952329e451781c7038a1362546c49909cd065611883dd007a065246cc8d902d629fc00a8a1094ff28c421989c494fb07145134a7994f228a253dc30905e125be4b7854294f328c44ff8a758cbe1a0a4b7c18d0f7923660078017142114be51687db12de14ba213c8d913a10dee64781c5192e333c5138ca3195a27444f58cc283ab109c1bd419599721ecc0ea81948a2b038c28a4a7198b6286a535c35b145127766678a1c8a5f14bc5164745838a333c4ee47418e821d1435f4a67878a25da134c02100460074516847304d1130604284c08c1b18345164a638f52113a52dca2b1076112252bccb1198d29561eb89ea853b288c3d8829c8f77319463386dd0dc628fa377c62309a627b20f1c1310f76078a374c6ef0dd1294e27084d28baf154c2eb4a4d880e28aa163ca2307ce0b1c5384a45890e149a31fc80501bd089e3c688e70cde18fc28083870d3605442a287170fb61a3a0fcca2f0fce089c0fc82c094871b0c09181f692eb28bc1e284330ae21f9c31189748723288c3d3856d0721290651882a9089528ee12c866d0aca1d5251bc1f51501287e323815e94332174515466790a2199a396c7a70e59283e5198491080d282e50c8a328c87190c54f49f7886227da4dec253092626f2190cdd10642374a500c7db04b127be31d869a817302e44f7803893ef123c004443b887600224f3c9e30fad27965148d6b112e174a2ffca230bfe23dc28d452f8a562b2c297465d8cba288a331c5690cc5277e3ea8dd2921324fc4738a2b121216424e4c97f04b1252624c85a10b11210e2a281bc84cb0994533483f8932277c2c443df907e210c49343d9878a25da14cc29907b20f7c37648a39b620fd45094127804201fa020c127002e284423a80408b07094c098812f07d6244c516414f8b06053c21a44df8932276c2c3419f833e207410c84de89f313e440c48958fce228c44a48358a221b3c1b346df906a1b7c4a4405380a628a24e2ca310a4a10ba4c5c1c5094523c62b689e311e11ba6374898b036d000e22f8003032d270620b849e937f12644ef8406937b1fdc3e24969944e0e6c2b289e30ca21ab4348825907ce1f9c4b44207944e278c10349b589322bbc22349ad829a0a22412cae11049212620a8848934f238421e492f94620aa434147779c52372c2f2892d0eed179e6d88dcb0bca20542f6892f0bcd268e0238a1f1bb9266625982a9111d09a6516825507a209a24cac61110d526263d2844e930712644f1838b144d05ae51882ad02d5253e518842d0811130e0c684c2911f0b844474705848e01640d4438f945a10541c7407f94420d8c03f82548ab708c438244cb8a82156c26541d3839e074c292492794d628ca24cc49913ca28ba303c0c1017a1d843038a2291df11543518a26917f14043c885d69083094c289862885d30ba46328279052e310453f8c66893728bc51389e709350b76510803f05b918764778a2a81b7036c51544d189a228b2142c28514510a4e249861c846f08dc14947bf813622fa110c221145514663df8518907b1efc493418b831628a240fc81f1455206e52d8a3282d305a451842118422288a3e2c9110f891756154881a89131224519434b8baa288a11dc34b047519a64208668810f021c5164111822228b21a9c353145504f609e8a2a847f08fc515451788f2145a100c83d040125064a08a2a880f28cc20385868aff15fc513476d85ce253a039c0a900e50a2651382890b05046e08d8a2a843f1db410f41c3838628ea055c2ad0155029e42080a682bb21040ae4197832e37422fac5f510ad25e600e8019036d20c6011801f036d033e01f80ce8327283c5154027875a009c0c9449d84de0e3c24e8259090e0aaa29fc53f106125de518842f14f6102a4b9c1c7090e26d4293452d8c6214b24a4c9a10ae90dd60e38375136e161a388c9e30e2119d6137845e8b4727244e78a3e899325244454313862628aa241ca2902c20abc219842e862711e40e28a2b01060c4c18b804900d200c220fc8a311ee107a0f1c1310c6e078a1e5ca2d0906) (ReplayFast.packedGroup 6 0xaa44aa894d022a1494017814706da046c2f582a515161874362898d10e303144d3451f8a3e1c5a433c36d1119217e48781c5146502e648780b91455215e379870284eb09d445688a904b1119624881c508c914a63ef852890871f7c4708826908328c42158a288fe707f429b47e5994628123eeccad0b59038e0718a1b12be21bc54447d58dc2316c4af85d118822a223e0c4db145516e619e8a070a46310226dc7df13a6136c48d41918b7206422f9c4ed0de616ec34e85f28f7f13b437985bb0e0617ca3dcc42b12e9059e37081668f5f363c4b1474d9b1e25922eccd8f0bb106563a681948f331d346bc469f8d3e06523cac69f1af11e2666288f88efb33144e842e985d2326a3bdc2e91939002e174800a84f309e464d46f384f23272276c279001502be05784ec89eb02bc27a433d815e3262184c309067913ae18484ea81c7038c19e4227844e2882333c9ed145d081e1038a2e856b0ad45194389871228ca28cc8b9146108de28c82368c6f02843df44579226115a287c50f146112060b186c283c718dc0f142a3854628ca119c2330901190e4898642808323ec333400f801e0102334c6f30cd11dde42189bc8ed3200c3a2c84d0f891ce61ae841c8e4f154c45f41918b7606422f9ca1d0be506460c885f28dc7289c65284550b8d1b8607184ea8dbb289c652845514ad1a765138ca30a1a295a34bc56d13c6229233ac48f10e114c6267853082f3288415880d282ef05e40bb80d68c9719f432b443b810611e4319435f849e0d7c21d463383921eba298c5310f8117d632784348bd7288c02c8866802b02f40518882801b00540068a110e4d03660d58231025209541b180d886e30dc41bb84a68bc701542514027804e172603583a68b8b23ec25345b5958a1e0a2cbca230a261ea432e4151944214040a8416f98ca319c4bc86e102dd160e3f98a2e8337066c082413b84a6124c311813b134d119623c89ff08c915de4b38d6b0aed10de041804880130d7c21b80088a5b24bc51743c994460f243198258870728bc14383828987288c47d829c816b02d43f2853488c328c40b0894e88af25c429643e38fba288a166c49913b6101a0fec769042a289a05cca3313fe071450740399ad605a41668bb5061213ac13c8c9d0e063294513878d124223e46ab869f1aee002c2dd833105e228a46de81fd146607143c88e87046a27fc66789d11abe1e646b985d91cb600e472d8a311ad623e46ab869f1aee27443cc89ff145228cc0e288fb1076175434180b9082a11d40978657124e0f8c4994039945636a423c84610072258c44b8a131b62115c3bb8a0e88af28c4519865710c2249a1f1c1dd05a600a402f861e869f105426142f1832a355c34f41fd8b6a17242e28da71bce0b345da830909d609e40058169193a16ec3818ca5144e1e3449088f906621e543c4879103fa1d340ca840f05e224bc51442f185e216d46d382cd176a0c242758279001605a464e85bb0e063294513878d124223e41988de7146207f43a68195081e28ac28485c50f2a1e2451988f31ad6178c2cb42f19b7a28ac28485db144e28c46678e5b107626a46d38a33038a31045da83091d0e35ac6bb879912c6160c6e481611bbe314c17889270a4e28b47148487063612c45288961069e115c6ed83e31b8a159c6d845e39aee1e622e4c5c51bce28bc4978a288b8b379c51984b3146116d62da8de7146612cc51845b59bce28cc51381c50ca9165e5138a33038a19542c1cda712c6177c6d38a290cae38a4516892f1ad6396c7438dbd1b92377c18d8a51069e376c6e28db1023627ec6ab8a031449143e212887e817327446af8d730a1228bc51684ad1c5238ec47c833113a21d340ca8a33038a3a1c39c885f1b4e284c23c846101710bd617a8dd0859b333c6528169144e1e3449089d10f22310414b8279193a1c0c50e874d08aa323c2dc85c706620b340ca8d6b1aee1e642ec8a290f221e342e48235146202ac2c189ff1bce28cc0e285270b1236f442984910b220abc4bb850f01061ebc42e450f9cb628c47438a331456369c28482d312c6177c02f8dc91bbe20e41a88a51025e195c287861e8b0728cc2e0848708ea11e45168a2b107618221a6c34d14550b36513878d0f2228a451985c90b8208d405682cd146202ac15484b3111e25dc2c1848710760d361a682d28b0728cc25981c50a4e16244798a4306dd0d66094898a859b28ac1a182e10b0505a60b48791188108e616682ca82d328a411c89fd14660d641708a2b05da2a5417582ef052e17d41848bb50b9217044438a3111e60aa432b8169145a314c3ef8c5b06a6258450d4359847227f45198359096628c22c1ca2b06260e8604180f901b300f406c4359847227f45198359038e071449784d9145d0d6611c85f501c62f2c1848bb513fa170451980ad14620aa42ce852711a6145a1a6c18d097909064028596847309042fa8309176a17042f5883b1456213c42688530bea0c245da88cf047105fe0bf8704847327fc2e285b50f1a1df43bd884101be08e423c89fd146508e61d08083146607141bc834d047228bc1ac85828743289c32587d70e95090651888fb0bea0c245da85b50b920a5c46d89ff0d2e0c245da85c90b6a23ec12089ff11b60abc2de85c101c62f2c11a8c6518ce1b74371878d0f5227f43bd89fb1466)) (q (ReplayFast.packedGroup 6 0x1aac47087df13a6052c517883b03960f9c26d8a230d72132c219876d0651132e20e86530c7a1ca429b411182c21f7c4e989c10222132a26dc83b086623ec2ea89768997058447087df1076120c4e081048763042c06e84cb10390b7e16e8a29144e1bc40a582df01ba0ec2265c86d122d0f6e4708a5a8763058424189c1134d0b761ed8a2102c20b745148433145614441d843db945210cc0b082dd145628841d88a2905ba052c5178a2b09061d140b082cd08661aac510842f08120a9c26d88fb0b4e28bc35d86b90d6a1af41e7851313f6155c3fb8253120a1f9c4fa84cb0c7216d416382590e3e1cac29b43b194461db4194c409028a271216ec14b145e27f45148a2b1442120c3a28a49144602ac16e835504be1fb45178a2713c61bc435a8a990e46139a16fca270d761ae435e83b1151d0b7651584790a4d052e518852f02c21f541ed848311c21f7c51480eb029610f406282dd0a160ca416f895f907617124a8c18f118231023eac417129d14be4fe8a2b145205ac392885c89b7051449043db925e28a20a5c10b0fa9010e2cd86bb00861bc43c686b50f05043641d8a4e8087289c514817f092228c4086814b02d6010c0d789fd141e28ac0b084db0cae28b2086c10d14620584514865707b504360bf86bb021a166c515817f0d761e344fe8a0f038e1ad43c1410d944e1bc44f187ff021a1994518842d02c210bc20482af082e14bc20a417f93fe28a4518817f02c228bc1ed8656925b053c12c491b9496219a48cc5771b61012662d8048821b289c4f1810c8c3335ac5148da91abe23e46b98dc90c321794504417f93fe1aec3c6817f0de21ad42da452f945a239c48c82590fb6294c2974919821626ea0bfc919145a246c4fe817f0d7a1ae45148a31055a10cc0b081c7144e28bc515849f059a155c3f489050a26288c0a2885c82ff28a44114145828a05fc29c49218eda050248dc6bb0f1a1ad42da4919946228a40b0865690df32944378a268113022412a4913946612cc50549118552208a487cda9150922a6509874c87b7239c2cd8a2d11521f7c4e9883b07b60db44e08110921701bc3d743259ba20c946e948f99abe0f02467c867150521be503886e917f281c5254323864606da45cc26f0a4122b6080852087831e641e045d791da175a2f3cda90bcd1cd651887349153039406e85d68097094430f804a914b289c6528455142d225e259890a808f011c717412d88ea04b238ac7130e2a1812447c45f1bbd18666ef892d064e228a308c611101a1864435488d8e061abc4608c8e8f5f1e5c3d745fb88aa17ea43fc523140e148c667885f11821ff4652886f995a219e22a857a90bf323c063484190761072183c3071b5114f6041853c904f28c40b1865682f3288406b8179007e10f2143c435140e0a1c08081b6904728c421989768c6f357c3ca45d78f1a175a16ac05b05a9027e04f809b09a618da40bc2af0d0628a22e1c0850b8605e23f1cd6109e11f5606e88228eeb10543ba474f925618320edca2311f6169c3d387e280ab01540ed46e98b1622c41fa466189ea2814080897a8b0b392c4c38e4c8a43225c514448586e61762232c95d0a4e16140e38a8c889f063c2e88c40886b314c3ea43c78dd228121e0c7af06e735ac6b9430994460d6c15d42cb8f5219bc29042b591ce1642143ca070f0e0cf20a9ca310eb61d642418461082e239c14d8821104e13f450041398272054c2c04285890a28ba0c7c3091436257c4378a7a8193281452f40c7949615ec3be809988aa1f92023c0470006376a024ca1b0365010e14383c0808328bc21583c6805f28a4017818f144e0dcc15a8a2b05960abc518804311c202643ef82a7031e289c2158041005e243c51989551226253441d8049145620ec48e894110fa1752024c9a7104e138406380c9018a288430b8a0d06c221f44a08193097e121c04286330cbe08c43e3804901ae0a143d282d486e715ac26942d580b21afa165c9ff146210ac4bb42b5856a0b2a168c62305410b2e48789ff080e0efc017818f144e15ac269825b1462217410142b5921e28cc4ff8a310856197c4bb418f921e00bc4ff8a33092228c434182ad054e074c15a8a0f0b12214c5158487128221f42ea415f8f22113a09dc89d15160dca020c95312a2288c09d804109a504ee4ff813a82b719ec0af413b9446010c017890f1466244c488813b0922096c04c874f028e1a54515413b8ada289a021ca3100860aa451440439462243c51984b312ee10ac514402f908200bc4ff8976805f28a4518890f1466197c4ff8955005e25442c08a3114520a9c1568a2712a62534488890f008605840b1861f04ba188c3d286910d8e06744338a188087255401789510b0228c45148a271082243c51989531226253448889c1059602643d2804304061c941df813b1499010e04c87ed14520a9c15682a9055e149442e888d1456051c0ad89a70fbe2384021813b1446086c27b882706c2063c1378a21050a08c450687c7102d0b2e513895512a2244440887a50869063e0c78660854b0d5423240b981720b5425c4229943a0bc205cc2cb05a100be4ff80b913f627d442f802f13fe28a4341402f946228a44878a3309221624243883b0b0e101c488802f04ba0454292402f8c46244448987ed055e28c426984f30baa250411487df06c2) (ReplayFast.packedGroup 6 0x314c52f83fd046d1aee47782248d7338a41d846b187ae186c18c462787fe189c48d8787015d1a3627184f48ccb0e94409462790ce0ffa30cc3d707b90ffe6518cad144e15ec1ff80c6889f13ac22746038ef61c0a22bcdb11072371422b45bb8bbe103440a8e2f0be2390472a85ba8bdf20ec11044c9928e13222d8c84d11e116166e883270b6112d625a837b0b65011e71e8a2f1b7a242c344883906a236c46e2804687cb24d425683e48a7b11cc1aa85268707254c4a28e3b1c9a0e0a023c047081a38a451a83a507c90e8e1c4840d0745011e6de8e3d1b8a120441c89350be2011c2dd447b9aae29dc6d88dc5090220e41a885ed07120bf419e847b1ca628d420688fd1ba60c9c374858c87cb17b42c243a3946a14f2023ce3d145e394c72a8e4b1c9a1b9c72083e5008d01b671583a280c7018403680630a650c2651180ad0611010e5148043145a28c40b083d393fe195a093c01f024d088e144866507a6088a297c9ff1cb614ba2f3c1b314e1178619e83d50ff1171e344840f1072177c49a85b7096e16122ddc3890a5d16ce19e82fc822306cc08845b191f2357c23b8d73102a17b41c482fd067a11ec729893510721a2422b8dd31b8a22c445143a39c5e0e8a1d8c5db0d1220541d84585871214f6729852f8a5e0bf229ac0b10a6914be23d833c874738ac51684a90e0e11ec19e82fd0746140e2f884b7074a38ea276ce53099738bc25444c78c063942199c3330bdd130e1998e44896f1fc42f744a98fe23912240cdcb1bc111de6e485e088af37246f0444189da171a005c00b0b8d10b627685ba87f7002c2dd43899d0e16c21bdce870b650cf674383fa865b27f45194305948e28a2048c09114610be61bd82528383070452142df8a0628ca09dc89902750a4e0b0884884e32444518424d8eea28b211cc53d145502e611c80b88493093412488330ec611fc2624245909e0e2211dc853136908460b38476839712a411d41af912e28ca057c167015d06a622b8a2c82d707242404167831e0cf20a9c07d038a11d44e141458c72000a021c043146104460b38a1a8217103c2ef4043808612dc0218911145103be00384c6817f02fc07740439462042c4fe8a3302a6333c0888bcb0dc21da41e787ed0086130c0a288fb0422135c2b482931882038c42b8a1d0f7e27fc0a38a2b0476094c1208bb710ca0584514865702d6355c72d8e87095a06cc6f3849f104610440e985850916123c4d58dbd062a21bc2974145944604460858a29086627fc0a989fd14660584088849f039e05120b5c9ff088212440e9858482a7042c3b483cf0fda05845138281134a141437887a513c6188c129856509ce219451482590fb61e0c4ff87210e3a270432b860c821728a40858a2f085a05844fe89ff1466212422087d502d60abc515830513a61f7c41d88e10c4e0412085c1af13fa3a1c5178a2712da1e94378850d0502328c71e816113ea379c4fd89ff1cb6120c4248d571c52333c4608c41052e13b42e3839f072628ac0d4867b0d6219e43fb82890fa20be42e28153137e10e446f8bb7003a1a344a88d5f008a042c3ca869f0aaa36f430c41a9835e28bc513896d13fe120c1c98a290b4e010c26188c113f61e942b689fd0de20a0471e89f51bce0cb41f08783176e1e144a882df1ad6355c6678a270a1a328c620829709da171c1cf86f30d3a287434f890d0aaa3a1c5158da9150a06a45098d731abe00742658406835f2b140d741ad931a04120d4ce5b00b205843ea80090906118442484191c5206a40d641af944e28a451180ab145e25b43d286f102c227d44fe89fb13fe1f542418441054e072c35882890536210c0d78a2a8397289c4b68a291446333c5e686e11182310407186f30d3a28746ab8a2f13fa27ec4ff8e5b02c21aec20c88491c5235ac486850d194613b42e3839f0d3e120c00487d51d0e01643b087a50de20a0471e89f51bce0f843c182a10f0a2edc19e87fd1abe12146b986b9142606a41b981ad8bce274c3ef883b11c2072c10d811710ea096439587528353289c7258271053209140d6825703521d163af89ac8d73289c16f8565087106be5178725035d093e0c1818101990026246824f0011044651881610cae10cc4e2876d022228aa2c2ca3113fe27f435c8a4c872723844af404393fa28cc4ff804284e301142c28271072506be2818a3282d728cc5178a0f02d606ba0a5c9d90cc9010e021814a8e5305844ff86568c27289c651850d0fb90d7e247835e8c23265430986108e3f13d452f46e3882e102235ec00b0dc50f1e1e382248d7727fc4a7423b883208ea35cc433145a28cc4bb81d3080e044233bc67715091ad66af837386e61d3230dcbe30c362f82355c0450b0a28fa16eccad067a0b7450346778b5a243231cccbb03fa32e22f2c023004214822afc0a3014a10e22a0c0c1018610e200dc019003614820a5c14b145228c40b088d889e3355c53b84f10e9914be71d8e291b520bc447c840f1b92179440a8a510c3220e405e888e8a1704041fa44db8abe150444442df944e3604501829b05bd042e379876b13b9037608580dd1039132e391836485f31d6c17c43b190720e0e743867685bf27642bf41af870606ba16ec831021106a621681610351052e51882dd029628a421981610fbe23841d8414b944228a416f82dd02c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba41b98dbd061709fc49483b084131e94510859b11ce14044cb815f0f220544298849510220824432825884ff355c47c8585076106765e68a231946289c5da84eb191e0c746ab839f1cb600a451784ad1c76379c5108a290e420ffc4d2869f1abe35ac0ce873b0f3212142b884f1074636a46e88dd30d6209fc4558579061608946de847a8ae3289c51088e71aae00a46d882a31b5210fc3ef868e8acf1b2c31d866f0d3514c636589ee89e314241d144e99882059c64786268897112c51444e394421fec40288e70a0217e43ef89970ade16541f3868f09a618d426e44c7878a256a23dc47708f50e8e51784ad1c76396c53983a31b7a37121d1c8390bbe0d442f683a288af28bc2568e3b14ee13c423b83b1102a14241f28da908ad0fc66ab83f106e5087600d821d05ad1196259895c87bf260429b43d1979a288c5da84eb191e09e451086af14ae0f7c088863913c1018651683d100c209521d4cd6b1aae0e0c6af8d73179a323c5da818b08ca040427a406180c20ea2232cc8f176a063c64b8cad1aae28a451083f1142613d42a084e287e7323c5098567003627ac2744029945a00a41da8a2887e335ac3be86eb03150f7e2758c8f04f21abc52b861902210ed64ff83b48783323c5e680e3192e328c6568a27176a13ac13c86af144628842d687890cc213d21c1cc8f179a038c64b8cad14462ed41e0857b0efa00141ee83d709e901b66b98e3b145e35ac5148e2b145a0ec40368e4b1c9a284c1f883828783038c64b8bb5144232b42bd877d0c721a321dac65702c228c218ec279085907f60fe8580805327fc01440c99216032454242a39ad608dc6518c41179a288c5148c8f176a0c7439d86a31b6506765138bcd1446328c3908d6b121a06741514387979a288c6478d571abe35cc2788373142a0adc5098be317c209bc4038438870726041d742b79aae357c6b9853085471cec35a419d87fe289a014c029146228a44fe8a2d079605f632b882702ca0b7a014c029033a28a45158a210d0624bc157893e8053067451689fd146628ac5148a210c96163c3d480290f221a04343808502f900a66d38bb509d6323c13c844f199e06443578a1d1aae1a7c2078a21145623b40ce8a29146228b44fe8a33145e325c6298c41082a093453d8e5b093e0adc32889e30546249c1ef88f3013a16c401487d6856f355c71d8a2f145a28cc23a8a27194a11544ae8cad1b7a23cc2bd8de71abe35ac0368d730bc10a8e0e381c50fa10a366d8828d070508661f982190ae106760ce8a2d13fa28cc5148a210cde1e442cd8387010a0a8c5168a33038a05f2151ca270f4a1a1c0bec65702fa1a920ceca31145a27f45198da7145638ac5148c8f176a113c64b84eb04f21abc6298c410dfa29ec667819d0322287406383a5079a065418e840f1ac20f044978de71cb61a0c32f82a31b7a0ed42848762833b38ec4fe8a33146228b4126818d1452288c6298bb5188229ec37e8bcd08ea369c5158e2b191e113c64b84eb04f21abc5108ccf032228740638195081e2394284883b06a6355c6af88f9056e00a4651831d14ee36c453984c7145e278c32887a51466192c15483d90d221b1c4bf8259033a119447983d2898f379c41c8d6b1cb624d435185ba856f369c5da84eb191e09e422786af199e28740c88c9718a6310453d80c7032a103c51585091aae23e42ef8d5f13fa28cc5188a2d179a11d47158a29144e25746de868906360adc6f382a911e61cd2014ca3308ea07141c5895d03ea017c0ef8029096b187c1e942b79456142451088ed1aae38ec51789fd146628c4516824d031a314c5da8c4114f6369c7158c8f144e32943818455038a29dc6de83df1b621a241a98dc51072103449a8e2f0be2390438384b51c9e131c21083410c361acc15b453194ee284c45685308e77357c3b545959442165439d476b9ad635cc3a944e389c60fd22f0cc8f14ee284c2f285410bc11d8e71e83b089c702f427146a398a61a8a3afca850f5e179400d83dd0af518065da860114411cae6298bb5188229ec3954753991e2ed45108a13031615042bc84e3020222e215bc2b70b1917864f488a487fb10341d789f280db38ac5168a2b1b4e242c6d884771b8a2054240883900da24d420685f11ba2374c1938389117a178417e41039882328c513810307f91ba63c984848193323c2f2801b0a820f744f480c88d47162c2f2801b0a8227a41ee89b117c62f84080880707e908de6478bcd1946314c5da8c4114f61cac511844f192e32b45138a2114be08dc351861b0dd116ee2d785ba8a9f266c12c43e5945e38ec1f24237991e31046298bb514f6153c2278c97195a297c3d982368e5728143c3854e87ff323c5da844f192e328c6568c5307fe2882390cc8f176a113c64b8cad09d609e43578a210b5a1e2433085788e3f1aa4496460194462f2c30085788d77155454283b0813316b404c8788818f2f3451180c70c4e2f8c5f08101100e25ea1fec6bb07f91c762a381bc87ff0ffc3e1857b0cc3186c52a43fd98a60ff22a7cbb51442153c5024237991e2ed42278c97195a288411b80bd018223bc38e4237991e113c64b8cad18a629ec4bd8661046d1c76271871e846f08dc52a8a5e8e07289c22a8ca5191e2ed451088a5044a153e34c84f50cc2030427143fd8a9e0ff411246e9991e) (q (ReplayFast.packedGroup 6 0x8dc6af86e9199e0fc418540899aae243420780c904fe0ec40a28a5e810300a40808bb509d6323c18e8d57199e0e7c13c80890dba287434f8ca50102067422a89fd1cb628c451784ad1c7628846f38a291ad62434083848301d638a4620818f192e32b42bd86e902a204046b58d57199e067422a8089194a323c5da8a291462041c0758c41031e325c656857b1abe35cc275831d073e09e436e8a1d0d3e2434374816101022884473895f055e10cc202841913fa120c71481b30a1220ec72d8029145e12b471d8de708f236f44d483b108ae0dcc4528a130ce635fc1fa835f017224c20a8cda71b7a09fa083cd57199e2ed42758c8f04f2022436e8a1d020235ac4868081144227ec28488e712be00a44fa831d073e1a7c652819d08aa27f42cd8de7089e325c656857b1abe1ba46b98107020235ac6ab8ccf033a11540448ca5191e2ed42278c97195a15ec6af8d7309d60c741cf82790dba287434f890d0dd2314c284883b010227f472d8029145e12b471d8de7144215c46de89a91c520ec422b8373044a284c2f08601087229ec01c85671881041e6d3811b0ebe0e8c6d88a131afe36042f4880b10660e344394101945235ac72d89fd199e067422a8081011232945da84eb191e09e436e8a1d1b5228ac6de8a210ae238a418e8d57073e1a7c2078029145e12b471d859b11ce379c486827f0af632b464b818f02d231042b781510cde14c422f84390201022604087a7033a27f45188a2f1442166c47380290ed223ec2b689e30112058424181b10052288423c8106836328ac3ef895f1076029c1578805092a28a41a984d3112610cc3278a6d122e15742cf84d503620962044c089145e278c04088fb176a13ac647831d1aae333c1cf89fd005212b471d827918a6113c5148209192e1abc6208d6b143a29ec34f890d10be25e441886b30d32065c1d78555020220ec37241b181ba17da083c7690f4e166c328824110221a5c10a81df010a1fd412984d30c460fac4ce81e28203396c6f38a2b1b5215c45428dbd0d71022651789e3010215b447d87a713fa28c4510859b11ce00a40448161090604043ef895f1076029c1578805092a124c51484d314da193c219855d122e167c26a85f701ba1b92080ca21146227f40408089090638a472d8da908f5022651789e3010215b447d80290ed21e9c0ce8a210b36239c328824110221a5c10a80890fbe1c740a3883b0c46134c1f58643133a07e40f1839506a626442fb4089999e27f472d8de7145636a42b88e2909e102060ce8455199e27f45da84eb191e09e40408a2b1b4e022465286dd143a28c46f38c8f176a13ac2848a29070628a45da84eb191e0c746ab839f0d3e103c5e68a31005223e41d18db107520ed439d40af8fbe288447383d0811300a40408a2b0fbe369c5e6819d08aa27f45188a2111ce355c41d8509145235ac1a980af1c521ca40838d5f1ae60222057c029010228ac3ef8a2111ce20ec1a98d6b145214246d38bcd033a11545da84eb191e0c746ab8ccf073e27f472d8a31145e12b471d8de704f206c42bd810701d631040c780af0d5e040450e83f50d3e24342aa8a851b7a0ec20d8c0811b4e27f472d847a820f333c0148c8f176a314c2278209192e310453d80c68113355c6af8bb509d6323c18e8ccf073e379c0148279089e08243578a1d0d3e23e420783a31b62284c28583048103067422a8ccf13fa396c5188de7176a13ac647827908f236f42b88e29041e36a451483d713fa06745188e5b08f215c4714820f1b5228a45e68a2308aa333c0148c8f176a08240408c410af6063c0578c9717c62f84063810714f6314c0b0843306be022418182ff03be08cc10981f103621c12044c479105502066b58d571abe35cc5148dbd14462ed42758c8f063a333c1cf8029145e12b471d8de704f20824620818f0d5e287434f890d090a0c2c1b98a130bca006c2a089e909720e1c0ef8c530102091c219805901110f5e65286dd143a0e0c6ab8d6b121a2ed42758c8f063a0e7c34f8a29179a00a451784ad1c76357c3748d7306161d343a983b507510e0e2bd8383195a310464b80eb0ba1083e5e68a2308aa333c0148c8f176a13ac510820f0af60f5c6678455041e15ec6de8bcd14462ed42758c8f063a355c667839f005228bc2568e3b1bce09e45108209188228a46b5818f015e1abc5f18be102021ac450e86150d3e24341fa86ba87af32941c18cad1882325c3c889150ba204440ef83d7097219bc29889e0841f36f45e68a2308aa2ed42758c8f063a355c667839f005228bc2568e3b1bce09e45108d5f08f6329436e8a1d0d3e23e43cc840f0762115c358822509ea31043c8891503be19bc298820f000515c6518845b05ca05f4514447b9b7a2ed42758c8f063a355c667839f005228bc2568e3b1bce09e41048c41145235ac0c786af08f513c66de8bb509d6323c18e8d57073e00a451784ad1c7609e42278a290d5e35ac23dca1d121a09fc34f86e8833b11ec0ce44838906242223dca27005228bc510865104820ffe513876913cd0f463c8843f0b2a1a3a1dac0eb188108263d28a210b36239c0af866f092a211c104419d976a13ac647831d1aae333c1cf8ca313fa06741e88a1d0d3e28bc0148769144e396c2568e3b1bce26943118a291ad60ed44868e29041231041c183a91abe) (ReplayFast.packedGroup 6 0x36f472d89fb13ea2b144738de70f1a355c34182ad055e02ec22f82590f4600143ed86411882063c379869d0b9e04346d4817d1c7a062c023885d179a1c9402c8286831738a46ab86130d3e171c21c8d57150a35ac486417d944e1ffc37883cf137a139c14d8902829327f45148149146227fc20a892711e6127a0b4c64b153105264fe814913fe28b451080090f820b8423c895c818f0f3c12080c682af0584219842e82a307545104149945200245138a2d144227fc4978a2f134a1da416840c994560bec06440af815e124a0a2c433065104fe49b84150e6a102419a8a45069904e651784ad1c76355c6af8799090a35ac13f412194561244179873880db369c6b58d571abe23e403641078abe117a081ca270aca1d6c2bf410193c619443d28a3a819712cc49740c9936614ea05dc0bb1441031e3b487f7137a241433140bb89fa04843168824815f28842a28398801327fc00440a78cca38a2043c5af134502062ac848080b3314c53d400980b200244978a2880b328a402c800904e1016602c8a21048200a45178087107602bc3d489fd001228c415488ed0b1e25dc1ec80bb144200a45178059001227f451882a907b225dc1208087107602bc476858f1cb6333c04084991306278c22e8039090e15bc05340818a1236f46d38d57176a13ac647831d04f2113c35785cf143a1a7c20785db144200a4517808908aa1f7c476883b06a623ec1208c970f52314c2c78081194a00e4656856f0af61b946af88f90d32131c323868909a6155c2a380c70ace248c1a640c78052323c5da8e2909c6310453d88a5063629dc14640bb8176031c24c898308ba121c05340c78fbe23b441d83530f5223ec4fa8a2f13f6163c16380bb0482046c15486e5098e191c26985570ad21c742a383e30516135c2ff84bd0bfa016c545891d12e615d419788370589029e3f781a90c12151c4de4081945e029c2698080815f00244fe86548113289c328824107fd021e5158087001211e4170882a810f28ac004865500b228bc513870109b10166518800900b20aa45144059801201645148270810328bc32888ed0fbe21a433385830cfa27040cf4059810228ac2848da71aae2ed42758c8f063a09e422786af0b9e288c0048a3100b2333c50e869f081e00a43ef8a2111da28a44fe8dbd0bb6115464b8c53179a396c517897707b223142188425010e0bbc17682eb11e60d4c2a58735093e38a420c826b0f86031c6af88f90d120c6c3b484e107ca02dc6e28db114ba08942bc8ca513c61e9432880a70ddd021e51585090bb6288447680290fbe369c5e68a23145e355c6478bb5124e149c1888e2908e209ac3e180c71abe23e4344831b10760f941a984b1016e25846e28db114ba229450a80af188101660048a31144602044fe8a2f144e19443d28a2b005226944f18a2906b6288447687df12ee0f64218855705161fa431182d5051e1a44162805905de0bb417583530a960a1427b80cb087901665178a270f4a0f644d2802913c619442ab87e90c460a3c5148a21145623b43ef859b124e149c2c3805908d6126c26984a1019623fc27c827d059e09b418f4081801227f432a4059945e26943118a270ca21e9451089690cce20442b2813909ee055c2be40099442239c0408009008e28ac40b895e808f27f423c852710a6205c15a4009979a288c0408a2111ce379c6ab8029176a13ac647831d04f228c472d89fd091202245158da70fbe27d46de883b02360d4c5148d6b0d0610ac4fd82af0baa1fec1b08c41031e1abc2e780470e4a0a4c23081610012016453f8e29082e104420c812508c6097466788430cb609ac2e98a1d103e0c54274840f04fe38f401782f907ce13741ce86310b1213141de82be808f355c5da84eb191e0c7413c8a2100520224515808114521a0c15787fb1882063c35785cf192e239c41d89fb1ad61f7c1a98509023636f44fa8da713fa396c5e68de718a629ec0238a2100520224515808114521a0c15787fb18822ed46298a7b1aae13ac647831d04f2063c35785cf192e20ec47389fb1ad61f7c1a98509023636f44fa8da713fa396c5e68de7095a00bc06483cd092238a42c48ccf090e287406384b1010e1a7c6af88f912c205242078d7308ee1a24267818b102a20e46d884b71b8a0e2420684ed0a5d032601484ad1aae2ed42758c8f063a09e4620818f0d5e173c72d8de7078208dc34f88f9081e11dc344883906a203246ab8c41078208dc47c8689176a13ac647831d04f2063c35785cf0d3e103c23b8de710720d445e68ca30e5635ac5148e5b1446333c08182a30d4637142c6840d06820ccc718838909861c1c29740c99c5212dc1c4852f1ca612a4717840d1b8a333c15140479c7a03241e684911c5216246678487143a031c258869f11f22584207847704fe011c7258e4d066e0ada064cc53176a13ac647831d04f231040c786af0b9e35ac6de8bcd005228845138ca3078208dc34f8d5f11f2103c6b98477008e284c2f2855f0a8217a44f4814907e502265188081144227f42448e5b179a288c6f38d5700522ed42758c8f063a09e423c8a0f080e149c6de8a271946123417282e7145235ac0be861f0d061464714849f055e1c94101813f08221064629844f0e420efc1d9826b192e1abc198869f121a38f472587c30af232b40448da90ff6))) (q (q (ReplayFast.packedGroup 6 0x1b843df87ab0f3e36f46b582f1071a28a451780ab04390e365158da702361f04284883b0fbe274c5018bb70d4e240430e88631136226411b804510de27f46ab8340871310ac50781d312ed0e1e5178a29096624ba14cc4b311e61cd20dbca230a22263c32e40af93c6288c057829882e715ec1a0415198a6113c5388151176d054e0218c53199e13946328979036e05cc0b88152868323e4375868913e220e46e28340870720e45178e3d074a0d7a1b9c68906e50d062068340869f0c6c6e280b78bda02dc1a7434186a228d4199834086f720541b9c83906bf17b41a7c9350683078c0fc833d05fb27fc17e43298b4e1ea4337878b14c620d44ff8375126626a422883c501860b2a151c04318a631045e58a89086a333c15143239ad6174a151cca50545084e54289f103aa0204109431d93c60a62187cd5704910a6651185a7072102fe237808d017d09ee34481070421010614c8a2f04f601040a187ce819f02142df80ce861715a44de4305805e25a216eca2f0ca20b72181c18d08350b3e1678a2a85ff288c5e6876109f508862f78a2a822f045c11042f994561acc3dd89cd0839009e5168415025e009c35042f3855e112a111ca29144e157c111414b944e25ec0a587ba844715041d784390cda088a004c44f18a61f0c00442a38546109a084c1a302ce20c434c810885df2f3421a8c5310c600260048787138d0a8e1518699138d0b5e0ae814682530f3c1208776808f0ebc02382d7025211f40f342dd8d222a3a168c7f709b626f2167c8e110810b16470865b11aa19a424942bf91c2152443a42b793a623843ef8732819335fc6c085e910660322152c44f054a10d215ac6b3135e2582152cbb7056a2f32151cbcb01c60b74511429d8bca150413883c6852724d40fc4213902a20e410940a7814e38aa146c20907f50a1e17483fa84ff1dec1fd420984121dea024c0490ef5084e49a84b7042509f645f88670fca1df2138c5e500360f72108c68901021424108426d8ee6172a088c111144509ae0df86a711f237446e98327064621ba124c7e31231082e515820b06da25ba123c899045508de3dd88bb12c108ce6b586ea844f0e9471d86b6843b0454152421383f2080c2d942119b5227c2107c6b7034107566de81d48053323c014406d8abe1504036420989d6179c2274049886a1b8402441a19caa0682101ce5306f507e672981a083e335843cc41e39cb60e220efc55508ed07562ec8476837f103c23b41b38aaa176a0d8c5d90bb5059e0b3893a8347281c49d419f8aee1d32067c0cf144100a6014862682031bc4080419d8a7a28ca057c9e3015d02ee05d8a3083171194519417f8856131a0bec7910acd05a64ed8982824f00640934029805216e20abc30f05a50546258896082930f144bb41458a9e28aa09fcc6518ce06ec0df41118a260a72086c6cd0da2147a014c111089d00165148005021a07145108029000a27fc51382a10ffe19f433d86790c46195c3fb8493145a1f140898a2e821b27f45194029805200140e3810d144e25b43d28a311452197c09f800512da28a44ff8112827f28bc3288769134a188c4ff89770273289c4f1814f078a10cc34886ad07ce1ee2089ca751461043600281c513fa28ca002c00513fa28ca063c1a3027502ee215897680db35fc6c085e9049211fc33f8a3e808f179410e4013950a23e42f2854113d221ba004c167195900166ab8bb509d6288400489ff0f1a001402389fd158a28c472d80bb1bce36f434c828114521ca400988270cae05a4629844f199e059430187bf143a189434f8a2b1b4e103c2c98509188229ec437806d092211d42c440bb946227f451088e713fe234c49b8a2b0aa6164c09f88f3124d02be37887590c921cb2023c0050c722884004878d13fe355c5da84eb145a38a431e87c113fa2b145188e5b0d32159c1408c41141e063c51786f312e2031c514842d14462f34203848f091636f402382e105ce0b946f3861f1382127c0a284110832314c1358167042224ec2d685cf0d3e02bc1088ccf0af502be09c8da913a614a2023c009145a28843e089ff13fa11e42934005945200245628a31000a011c4ff89fd08b60b941738059896a28c2023ca2111ce1e3451585531076044c1a78220802728c44fe89ff0f82116c43083d2800b2b140048a2d008e28bc1e780bb145228840048149145a1e345628047145e0f3c057810d1b52117c5da82271882031c5e680591c5210e412c800502a228b45178ac5018e288c1e78a3113fe05840bf815702fa004c0a2415198a629ec1438a2100121f044ff89fd080e36f46ab8bb509d62b1451783cf044e31040c786f3085a24ec2e787e711ce27ec4fa8151095a38ec72d8de70316355c5da84eb079e089c620818f0de610b449d85cf0fb628842568e5b1bce06743ff8ca51ad632b42e9840f08aa19dc1d8419d94620ab415383cf14421f044de8125093e058c16f418b87b223ac3288ca5195a35ac2e9840f0762115433b40bb8ed22884473878d0a9a250c48287f70a7e26f2057ca2111ce13f405780ba82fb1da4157852504ba26f427b862880b328bc51689fb13ea28844738a270de2278c3ff83cf09ce05f424989bd05362b8427b8820808f28a40048a2d14421f044ff814913fa28c42038499141e289c37881030a1a2ed42758ca30882) (ReplayFast.packedGroup 6 0x10444fe83891c760f4c71489bd120a12b44fd89f51bce36f40e580650d3e35ac486804d039e00744e2835511f210c40364091943a180c0d189e30ad60e144b0406d92ba06e42348186809b333c0218c5304fe0e7c34f83891c7612b40e58407059a123c24580ef0d4e20542f681e305fa0cf40fc893510721a240098a850ca215ac0368754808f28a4055821d145d00f60328a29015627fc4fe803d0f1a16d40e38066807b28a44ff89fd071228bc05582bf145a1da42568e3b1c5227ec4fa8ac5036a379c6de81cb0ec2010c6298ccf176e13ac227809106c223ec4648bcd1ad603d401e81c70de2241465287bf0c0613cc1778a1d084e0bc403781270372242c0648da90e8631046ab84e50dd61a640dd88a90462020c023403d945227fc048836101ea35ac0218c53176e23ec5e688f5051a08244fe8389145e02ac15f8a2d095a38ec71489fb13ea2b140da8de71b7a072c0328761199e16d4315878518820fe40b38a1d06620bc401e804d1882007441e82cd0d321acc3dd87230e6209d2026c04d00de06e46d482b71aae1bac45485e9140610e417d820280cf101c118808308f2019a093c03d08be1dc432389710daa173207ac24b13ed037e57687df13a60ae2048ca2913fe27f41c48a2f01560afc5168769079e38ec71489fb13ea2b140da8de71b7a072c04881c70de21bdc482840701ea123c2458da901be333c0218bb7089e314c3018a1d09d61efc25684111aae1a7c07786a7102a17b40f182fd067a07e449a88390d1223e40938c4114f621bc63281bb03021d9c041818307ed037e24f816310b9024651489ff13fa02ac0e98065145227fc4fe8389145e02443b081cb1b7a06d46f380ab13f60afc5168e291c7616d43c28ac50c5631040b1849f1382073c203848f091627d401e84110dda037c01f8805046a04fc429847912b904fe3a3808307ed037e40280df134e2f346d4813e83a70d5423c895c830f0c844ab803c824f010c2278c5310fe0acc43140ef864203bc01e40f59076185a048ca2913fe27f4055820d0122299451489ff13fa0e2451780ab057e28b41e787f7137a2b14032862b188216d43c28e3b1c5227ec4fa81b51bce36f40e58761039e058c203849f091e122c01e80f5055e25dc1058da9040a04fa07acde71b7a236c3a388e11b5208140e94091945227fc4fe80ab00ca16d411a8ac50c56049c15783d912ee1094218824f0396073c0b18407093e122c37680d1030e060c29c814d03f607fc0f782d501ea095c1ab8090849f0d5423c895c824f28a44ff89fd071228bc02180ab057e28b41e787f7137a2b141688bb718a601943158c4114f60a34104844f036a333c46d8747024e25ec0d18a1d0662093c4708da900ca16d43c28235145227fc4fe83891c7628bc05582bf1c5228b44fd89f5158a06d46f38dbd0396333c0e78163080e127c247848b082200f4376804d0b861fd4437424f86aa11e44ae420d86aa11e44ae413f8086314c5db828d199e355c1cf820902ce28740e9804d069204fc41e420b8c5e0b4a102cbcd0e5e06f20e9c04318a62edc1468ccf1aae0e7c1048167143a013441e8c650106093a0dac9991451067e5168143879e26f2064c9f9033d01966de8064811b35ac1a0406584da28b420a820d145620ec4708a2900861ea45e684350f4a1eb46298ccf13fe27f456289f507a602fc0648c41151201944378c650d321acc0b882b50aa2082a032cde704da38ac1068a2b0a12369c66780430f4a314c3d48bcd086a180c50e86e10f7e0bc435388151ad628a45168827082a20ec47082d9194a1eb43b0890b00ca1a2471d8839092202ec01a815303a614940b88bb7040a154c1db808c8193379c1368e2b041a28ac2848da7199e010c3d28c530f522f3421a8603143a1b843df82f10d4e20546b58a2d1076238451482d90f561e7c3d6852302ea00d471d806510de218c5db85530a02175c30885ed03c60bf419e81f9126a20e434480c9150a355c486408d945a0eb4181853280cb28ac6b58de70a12369c4858685145635ac6f385091b4e1eac3cf89350a06078c17e833d03f206847258e4d0d6e25f42068a03070e371201ac827082a0e3424880bb054e074c29285d50f8e24f42c4808d040a0d8403282bb08da00d40a1825507561bb205fc9ff071a0aa41ad80ad061209dc14c897700ca07cc4158425067e02fc233892500b21bb41178265036a09520a9cc410cae054c1e68e3a82a724d428181e305fa0cf40fc81a11c96393435b83ef081a054c10bc30f1b8906d610b81b484e735ac48540b7863602da136c20d145620ec47082d900861eac3cf8ad5079e1da44fa811b0c1e1f7c4e987ed137a124c52d861d09e604ec1b689a1131a191c36280c5134d067e6ab819e841b27fc4fe8a29015608c40e2808308f2019c34a420393ae09b20d8c797036106e63448839126a07e419e82fd040617b440a879703a9019e42e8123041a05aa026c9fd095a06543538d6b102a242c1b9403d9ba2374c1938321064a0bdc45388ab116222bc13989a112d6263436f82590dda28f418c826f151606e4026803d00cd0afe413862485730ae443e82be871b12bc2188828870f1e5c4f842d9870e28b4517849113fe27f41c5406780ce0b642ba438793ea0e1c6f38e3d199e010c3d28c530f522f3421a8603143a)) (q (ReplayFast.packedGroup 6 0x96c00986f91456071c03340139452010c00380130076288c4fe87a90b4e18ac20a88e111f620ec2ea89ff0d0625dc3108035145e0f1416985b5036e27d44fd818d0f0a08843238090807727f40098a2d0fbe27d4021800714461ea42d3862b1452057447d883b13fe17543418a2f13f61da40a186230a2616d41b387850276064c0938976802728a4515801313fa27fc01ac65702ca0afa009c0071446010c51487a90b4e18ac51689fd145635ac47d8dbd1c52072c6d48c5317963104544843504fe012466789ff071228bc71d8129095a2edc0848a1d06620bc401a8de7046207140418479110a019c462895d091e096c15681650076214c0a1850f015e0f8c6ab82a3021e243400981b905ea033201aca2b05c211e44154007800e19f40268a2d07a628a2003c04300ca00f40268a2d01be28a44fd8415145620ec47089ff158a27d44138007055e20144018933120a25642da82d30f0a0244326849304ba15240a0834d00be0a0a003c04300ca00f40268a2d01be28a44ff882707a627d456289fd1456001c6b58de713f61054715883b0a1223846d38c53199e0a94253839306c223d45e680bf0dc236f403786f10f7e180c50e82f10d4e205401a8bb70aa6221c0308035176e01bc0e3803d14562384003883b094e0d841c9804d145a28a44ff8827158a124405d835d054e1cf43e387d3120a1664062805b14de175a030ce3b00c6333c0218c530c0628745e68509113e01842f681e305fa0cf40fc893510721a24485886f15123104393810d01fe0d9c02d80e501da0db405482db0a4a24ca031c1931272114c0c689050f7a1a4c27b817b00b6175c16980ff126603b4054852480c3203430884fd0bad00d60268e2b000e379c01e8a2b0a1228b402180df145227f44ff88e11076129c6de8da7054a0e4c5e686e1199e01bc37887bf18a6180c50e82f10d4e205465289fb13ea23d405f83d3158a35ac20a876110c621bc48586891072054c0bd80ef0ec200f45158509000e0e4c5e6804300ca013451680df1452369c6f388e1107627ec4fa84a711ea02fc152806f0de2333c629886310de27f44ff83611b7a38ac37087bf0c06287417886a7102a32946b5890b0d1220e40a98827158a227444f83c306ce016c045804d145a019401e80df14520f4c0bd817500de1bc40e389ff14562384003883b094e0d8407a8393104e2b144fe8415085602ec01a8063054e29843e380f100c20d8c482826f09e60482045ce3b126a140c0f182fd067a07e41ea880d011603dc43280f1120a00043e340ef832606343e987d90f7a14cc482813d0f6e13cc38b870f0e26096432383de80df00f40268a2d0086019406f89fd13fe28ac47080071076129c6de89fb13ea23d405f8393179a314c152827f0ef62b146b58de71c5614246d38761199e16d4315878d0f0a31045db886b02ce20f450e833100de242c17881b10d12205441c84b703c60bf419e81f9126a0f3471d4091945620ec1ec89770d8e024416940bf8d320be2030c2bb145a28ac41d88e1008608043e98955129a064c16a86bf0d8e227c44d80ed01ce1b6424e80fb01ee03f412a806107562492003c043007a013451680df145227ec20a8a2b1076238425980ad05520d6c13b804712ee167407a8283084a0cfc4fa88d71056119c49286ed000e08bc12180bf06520d3416980850aa6063406b8193141a216411e82fa81bf01345168a2f092227fc4fe838a8123063409d8192809b36f4021803d145620ec11f87df0326226c4b08c530f822edc1468209089e183c2848da70ec2333c514804d0cfa19ec33c866f137a124c6208a2f1c7a29ec0d18a1d0662032c6f3839313fa35ac1788bcd0d4e20f4485868910720d446ab86eb00da0f4c714404d807a0194515883b11c20134329406d926a17c40f182fd067a07e40d08e4b1c9a1b9c35b833707f9013638c872f0b69011e19a8298807b00f433e8a29008e0f4c51640479452010c01e866f188219e433d87f7036a379c6de80650ec2314c66789f5008e27ec4fe8769137a1fb4482806d06c223ec47a80df179a35ac6d4843515120134024860302ce20045db404d943a27fc337867d0396192c24f80f51c52355c208813f0086314c13f8ccf073e0e2471d84ad0d3e2434026801d02ad01b6021803d0cf6011c3b489050cf21fb44de84ad13fa27ec4fa8a290cde31043fb867d036a379c6de81cb18a6333c4ff83d30712127c7148e3b1aae104407782af110235ac21881271b5201b45db880102521af45e6839f086a2a243018a1d0d3e24341358013102a17b40f182fd067a07e449a8839027e1a22036c043007a19bc33c867b0fee011c4fe87690fda27fc07782af1102049c6d489bd09b631046298ccf089e082453d8091145202ac01e8043008e06d44ff8d5701de35ac4868ccf18a60a341cf869f055e2204218867d093e10444fe83891c760f4c71484ad13f627d43378de71b7a072c0c081cf003a0d5447c806c830328a405589ff13fa019a0abc8f9037104fe1928186824f055c169830112b903be021803d0cf2011c3b487ed0cf61fdc4de84db0cde31040da8c53199e0a94253877b11ce2edc53d8091008600f43378c4118a619e433d87f7036a129c4738bb714f623846d4876d145202ac023876913fe355c66782a504fe0e7c46f867d093e) (ReplayFast.packedGroup 6 0x289c050834a8123226447b837c8117229410b408793e20a74187407f944e278c1c087d680f306241ec406f948228a2035c3e70e2e096432387f280cf1b3c06e836680cb28b44cb860d097618ec06d406394560fd4290889f0556150c243885480af015c0498097147901865158a2d0fbe066a027c0eb18a5013645988b512c101160c687ea801b11d40064043809e178a01ec6fd00d6093201dc989144d00b605e80c10289007623a818a80271a24124834e801728b471486e706bd00260fc82270341001e02180070012002c5168a29002619f41e94013800e289c00487a50de2194414487230b69002e51387a50de219441448757134a14144f189fb050227d41e7876902860a6c24986230fda13cc08087e7058221dc43e800b112a108a005c30505b900265188a2f1452001c1408a270856002433e867b0cf21fdc0228a29001219f4026804318a6001c513850d1946002c6678a29001228bc215867d1aae0e7c33d86790fee38f40098de7050227fc4fe83d312ee0bcc3718e29055a0a943bd869d143a1a7c0168007144e23043d286f1003a00ec549835502d6048c11880830e8a079a016c637005a36a428482c5056e35ac3d18439007900b60218007144e28a40048a2f085619f46ab8ccf18a6004c33d86790fee27fc17982a50ef61a7450e88f90a1a328c005839f0d3e25dc15682a707a638a44fe8e3d1bce0a04016810b102a01840098de7199e001c0218c53054a1dec34e8a1d11f2289c2868ca300160e7c34f810b102a28a41408e4b1c9a0cdc1d780631ad61baa031c9f1010220e46de806c80c317b40f182fd067a07e449a88391b7a1a22026c3d31459011651588e10b56188c24987d3022e105c4ff8408807b1bac6de88a9037100b651780030226047c16f4009999e001c0218c53144e0a845db82090d3a28744608c41052e113c2f98a2f0026379c14089ff13fa355c34f800910a620ec5158da91b7a00ec47c81bf007a002441d8da9199e001c0218c53144e0a845db82090d3a28744608c41052e113c2f98a29145e27fc6ab869f13fa10ac4bb8a2b1b7a214c01d88f9037e230c15789fb0de21e942da878f0f0a38f40098de7050235ac0168e29014e1054111847304760d040818dd305ee000c4c6812b031a086a016c0131bce002441d8da9199e001c0218c53144e0a845db82090d3a28744608c41052e113c2f98a2913fe355c34f89fd145636f4429803b11f206fc1408d6b0dd609ec41c85b70c6e38f4016806d020e084a01eca2d1c560e3c40a80030d120e0a01dc01d08f2149a016c0131bce002441d8da9199e001c0218c53144e0a845db82090d3a28744608c41052e113c2f98a29145e27fc6ab869f13fa10ac4bb82ad145636f40df881513f61bc43d285b50f1e1e1471e850d02de011401e82f7044a1a243f1883900d9002666780070086314c51382a1176e082434e8a1d1182310414b844f0be628a451789ff1aae1a7c2158977055a0a9c1578ac513fa1bc41f08e3d0026379c14087a50a1a328c0168a2f145210ac0038a2713fe25dc15786f10f4a16d43c787850502013466780070086314c51382a1176e082434e8a1d1182310414b844f0be628a451789ff1aae1a7c2158977055a27ec4fe8a7b0de21e942da878f0f0a38f40098de7050214346518d6b121a002447088df1b521aac01d89c7007a15ec11286eb121609240ea8081107216dc2f681e305fa0cf40fc8935146a38a404382230b1500260218007144e23045148a2f13fe355c6678c5305422edc104869d143a35ac4868c41052e113c2f9869f085625dc15682a7055e27ec56289fd0de21e942da878f0f0a38f40098de70502143465185c511b6288c5e688f50f421d84004803b1b7a15ec27786eb0192075413d88390b6e17b40f182fd067a07e449a8e29104e0b7a026ca2b023623843ef89d30baa06b41bb402d945a0f4c11183a500b2209c0268a2f145a0e9420a8e3d04d20e3c23982e700f206740018dbd0e9600b400e83910db601fc31b8363036605dc6b583a7060e0d02026ca2b1b4e14241c98d6b14462f344868761001236f40d98172807b010c0038a271182310462982a1176e1bc43d285b519460bfc2b6872306ca1a5201dca270d66052c3dd802113b21d744e58275130a27a201ac1f1150a1f8c12481d501020dea009ca310086001c0098a491446289c3d286f10ca20a244d28a29055212cc4cc80350cfa19ec32b819e806b1d5c32889fb11821e9437885b50f1e0242009ca31145e28a40654007946227fc01d8013006a20ec51486f5000e288c2d388fb05ae175414c8043000e288c51480130df21bd437b8493006a169c16b803b035e00f441d88fb0baa192c3d4818b12e601340e384df0b4e1bd416b88fb11c200043e9837f0836023c04288270a6a0162026c90509e6144c16783d9031100f651780ca806b00ec00986f9145228ac4ff80348077010c0038a29002600ec51689d30fbe23844fa86f50dee288c2d387a911f620ec16b89ff0baa27ec3c0803d0dea1bdc51185a711c21e044fd89ff145a0b5c41d89d30fbe27d437c81c70f5211645178743137a165c289836703a204ec42287130c1a105c105840a807b046c52d8715019628bc4de860d0b2e144c4c684a506d100ee4ff8a2b145a004c37a86f70df2071c5078a2f137a)))) (q (q (ReplayFast.packedGroup 6 0x16c0238007144e11546678c8f194a2f2c21a866b0af6314c17486dd050e287419882f11ad61cfc0e2801d093209146de823109660b841b78a2b1b4e048c08a85090d4e242c3cd85a1145e38ec344838b082626a41ec84211c52226c4bd82cb18822a2404580b680f3126414889db0a59011e0b280b30e9101165148005015a00f451381c5003a126412284b3018a007c4cc835b015603d403c8a2b065623cc1b78047125e143c495897704be048c0b58a2d145e0f144a4814d0fbe1da424382c302b61fac06a825302da0fa201ec01d0932289c0028a23145202ac03c88f306de0014511800706b612cc07a83091332071424c824504620314091816b023a1e6c4a48255090e00f430480850a1e079416181e9008901e625989fd052101160f687b4803b28a400e82e11b4e36f45158509199e007c6298005000e323c17486dd143a0a1c1988a2708aa32940228bcd086a19ac2bd81950d4e288c17682eb11e6071411883090282048c08a811d0f3628bc71d852104aa00f46b584ad1216011c3448e291aae1bac4f88dc513fa02da022c01d05c228ac002800709660cac05f82ed05d60cbc4298a27038a08c4062801f0b4e1ea447d86d311160e14145804513fa007442982e1003e0bb417588f3065e0cac00284b3018a28a447d87a90b4e01e439f8511023205040b5814d07b21b0203cca2b11f6224444c889d11160a2c1c286d30f52369c00380bf144e08c41b6807918a6323c17486dd050e333c50e8331144e071402d85dd105e2f2c6b582f1057a10c421580b9123e032203cc4d7028204540b58a2f029a0f644fd82cb00f21b040c2864b11022a2c470892b145a273c384834c808b0fb42fb8a29028203d402d8123022a20bc15e8a2f01720f14165898b03ca0b4c2438044803b007c6298005000e323c17486dd050e333c50e8331144e0714259801d144e27f405d401d94462f2c2d387a911f635ac178873f0a3627f41bc80c11b4e28ac00e883b11220e14064c89d145e056412c8647084225841168dbd144e11546678ca5086a19ac2bd8c5305d21b7450e890b0a121a240df89fb1c7628b471483e713ea02dc5458dc5061e22945448c41059618ec4d081a50a6d03060e284b30ca902ee0028007017620ec05681c5046212cc0628379145e28a44cc81f306b6149c40d8345067e03d414888c5090e145c5168941010a216c4bb842506760b0c33a824303ca095c0988171018102ee0568231145602ec1a183a0818b0aa451440c18a4e121c3a740bf8832234205dca2b06860c4a057c65506221822050c1eb0022284200fca29003e10cc15484b312ed007e4fe8a328033006400f8021006102365168415025e17243504087890e11e43048155128101360268087116e1eea043c04d046d01a6034823880cf289c322847f0af900ee64780868067071c0e2803a802f23ec288856d0bed0046008800480271a4438f4011945227f451989ff12ee0f14411842b145e02fc4ff89fd146625dc2158a2f1046001c0088a2b107623846ab83c513f627d466787df002e11540e28dbd011a004c24c85870b12017c243803307b6265c33782c900ce0db2009c9ff13fa28cc66789f513f625dc0038d570022208c215801708aa07146de808d118a28bc2568a2b0fbe046c6478c53050e0e7c1748e3b0862142441d88e11b4e08c400080bb014219f433786230c42192c4958c4105a61064714829700be118c148831107b612f43ce81510c1a226444d85470d5e0c8c0988237176e287435381e51ad629ec0fa890d10de22945428012814328cc00389ff0462355c2158a2f1c7627d44fd8017038a02ec0608a3313fe27d44fd8017038a28ac3ef811b085628bc41d88e1158a1e043bf80af0142191c09a84bd0cb20c4402f8033132e019a050ca33002e28ac3ef811b085628bc41d8001018a28ac3ef811b085628bc41d83c50ca21d04348866701420f9c48e898d0f72238c30e40c5815e191c32684ab04a61c2c432842906da09643f382e2818336f446284ad14561f7c08d8ccf191e314c143839f05d210c4284883b11c2369c1e285b501821f7c470899705921a2c03388191192212a060cc41052e0b4c02f89270a4e0c44714847107b612f40a884631132226c2e086af064608dc1158bb7143a1a9c53d886f114a23e400940bf945a1bf412684750c9605a402f89271056071c51387a50ca21a44354814f1391023651784ad0236323c6298287073e0ba471d8a2b0a12369c51987a90f4a1e7c5e68ca50dba280c21a866b143a0c8c2bd86a711f21a2405f82eb1bce023205fc4ad145614246d389271c5202dc6e2823313e102ee6de84ad14561f7c6678a33000e323c6298287073e0ba4284883b11c2369c130860705560d4c4d4806306222edc5e68d6b05d6017c22788630052174c6f38033111a1a9c50e8340815f28bc515883b078a155c35f86c70fce039c38b825905a6238c36b805f12e6187200bca2b0fbe046c2158a2f107623841e28001144e26944f187a50ca2188c09c855703ae20443f384f9063e017c4b983db0556091a008c9ff002227f45198977002e000434a885d079612640e38a871452208c21580af145e269431140af878a289c3d286ad085628bc103839b134a194457885650f7102860eb88711021025e04285bf02f101fe4d2807e8127) (q (ReplayFast.packedGroup 6 0xa2032c2fd13fa0cf202dc9fd124d002e4fe800a80af27f4036405193fa0d0201ac9fd006901264fe81e2808f27f41e6404593fa283a01cc9fd007100f64fe885c806f27f434a403193fa111a013c9fd0b11008e4fe8526804336f428489d4803f01a418b401d81561f1c0a08a110529003e5168475001e058c0028231004d001e0038004802b288c07c87c8800300044fe8a32800328a40028007018a0004516800d008900060028007046212cc062800108ea011c0e386a5003a0a642934001896600f45118015018a007c02381370002097c0b5814d00421c044db8a27022a28bc1ec815b0aae1fa412940218042121c0028007000210ec51587df0246011c0e3823111a6008c0028021000205ac00a8047026e12cc01e8a2311a615b42b18abb144e07bc148832b06720142011c7eb03c900860008005000e05ac0918047038e08c401e8a23002a18cc00e845d03ee1f3200ec4c10009000600a8047026e071c259801f007a288c3d485a7018a001400e8339016200041ba86230ada158c55d8a27004200f45118015008e001400e80b3067202c42b68a270ac604dc00f80010c4612cc1ba81c70f52169c46980c508f228ac4fe8913145e0f640db84510c8e287c14240218a4e1c6c4dc890707b20f2200ec015008e04dc0e38ccf003e00f45e5843518a601240028007191e1abc50e81910966288c2d388d30ada158c55d8a27194a1154335857b032a0074243847900a20d1c5158da7065627f444d850906f228bc256876900ae157c6b58439019206a402d401d808e071c25980c5003a00dc1b789fd0a4d007602381c7007a288c00a856d144e158c00280070062008c01085e5032e1f2c02b89fd0039016e2cb8252806f059401b4057999e007c01e8bcb086a314c0248005000e323c3578a1d0322288c00a856d144e1154652866b0af606546de8e290966369c4fe86a7125e38ec6b5890b0d1202dc6e289f11aae1baa028c23114461ea42d3848708f225043048a2b10b6033c4978a2f13f61da4311863f02da134c2218993058e15ca018c4b904620d6401840478966007c01e8a23125e28bc3d485a711a60054062897707b2011c5178a230cf219ec185404793fa231c46685690ac613640db81c50caa28ac3ef8047143e134c0bf404790960db424c899f089101160088058807b00144fe8a3300ae27f40028015018a00f4243804500a2019402d856b0aca2af4023806f015628a2037c6230cf628cc17582e1000a001c25988d3018a0dbc508816b0c6611744bb892b14ce05340428671077202941424047800a011c0558a28808f03144fe8a33007a121c03282eb0966011c517836f142205ac22e83b912ed016e0028a33000e08c451381c500b6001405680530e91016e1b781c108b9015e51589991451011e4fe8a3300ca00542b6801f0f4a001400384b3065602fc175832f00a200f424380ad011e031402384b300b60a3c0a44047808e03c4074836f142203f4091845d1452128c287805680cb00144fe8a33002a023c0568071008a00f4259831113fa28cc00281c9018a00440a08a2880a300144fe8a33015a005404780c511e601c4008861e808b00144fe8a33000e0314516800d008a004430f404593fa28cc51680c509661cd201ec9fd146612cc062803d145a1cd401e800513fa28cc0038a2d018a0034008861e807b00144fe8a33015a005404780c5002200f447980710c3d00f601e89fd146612cc037403d945e27f451984b3018a00440028015011e02b402280710c3e1cd446988c711ae1f7c3ce8231007a02841288655015e149c12f812312ee100c495829100ca04cc2358471137a01d40928179012a1bb2022c005018a234c4fe8a33118e235c3ef8231096602b419588f305c21814067844d080500f60298748803b28cc2598654802b00544fe8a32802b031400f80050966007400a867d02ca058c47989fd11a623344fa89fb0022028430f80b100ee00f402281c3016a22441458051019628a2028c7a5145e29ac32887510d9216040638a2a807b005406280110c3e097446688d3007a28b433e801d0966288c0288a29125e28bc2d8831d04a62044321404589320a4201ec015000a001c062800d0022187a00ac4b3018a01e4002803d002a26645144015802a00f44fe801d0f4a00140038231145620ec3ef8a290156032c51786510736278c3aa81c5017608541b78123131601140f240798e6a28b2022c4870fd5005651488cd008a169c00a4045802a001401e899914561f7c41d835b003a1bfc00f87a50966031439a892f145e19442d889fb0e22024440886230516125c28986c9078a13244d0894b0bee074448b85a30a5500566678005000e323c00f8c5305d22f3421a86af143a064401e899914561f7c41d85091b4e0d6c00e86ff13fa36f43d284b3018a1cd44978e29145e38ec32884ad13c60dfc6b582f111160e1400a88110c461a9c14589610d921c5c6208a8904fa242c34480b71b8a0c3c27f8125093d00f600e8a2311f628a4028803d102216c40658a2e807b031400e8a2311f6169c0288a2903b627f43d284b30e6a24bc51785b10736278c34b80c10c1628ac1f3883b1106104c0cc809f04a606f449588ca803b12cc00e8a29007a23cc03c403d945200742598079000a031401e88fb003e1ea42d38045061a) (ReplayFast.packedGroup 6 0x38402c808901a200fc31f401993fe28bc00c8853107628ac23c8023004a28a200cca2f11f627fc00c81c5008a00d200cca29145e23ec0018ac513fe001451880070156004402a868300f228ac15787468007288c47d8ac513fe0014518800700b6288c47d89ff038a000c2488045048a00d2001c001000e355c6678c8f17961b8413c842d073e288c3d489fb13ea2b140028a311bce28bc51480110006058430f8435001a1abc7148a1d0d3e01446ab8ccf0002001c6478bcb0dc209e4216839f1462000c0b084350d5e287434f8005046207145178a290022187c03b84cd001a38a46298165001212b471d89ff1bce11e40518a81006e027c00c817b02e208540fa8c4118ca014c03d8a891b5200ca028ca2b1b4e0e4c6b58051121a2a1404d881500ca02bc41c405b944e04445148055145610ec02c8a2f004a1a0c156803c80b300243b4807e80ab289c00088fb10760e4c02184950a3900d65158043145100ce45280348007288c5178a290002001c0e280050462355c6678c8f17961b8413c842d073e1ea44fd89f5158a27fc6f386571c52015423c80a3016a2a0404f8019026208546de80531b5235ac4f2803300061a9c40a806510721a24542890d143a1b7404a831c80ab27fc0008a23145e28a432b8e29000e323c5e586e104f21ea466789fb13ea2b140028d571462379c5158da70726003c6b586af00d228744868051150a026c40a8065015e20e2019c0bd145e191c0528a2311f62f2c00482c700d614dc62086d70daa0bdc01940539b7a38a45118a2f1452355c6678001000e323c5e586e104f210b41cf8a311bce0e4c0078d6b13ca1abc50e890d01222054032883901261bac03d84950d2d01460048a2b0fbe238441d8a231452001c0e2823111f6360404f80631012121c043879b058e1f82027cd6b1aae2434542827304e2001c6478ca30cd601d200dc007038a00243ef88e11076001411885e50036027c03184b9090e01f42d288a11281012e5118761179a0c54431804f188100860008de70041004e66780011462004c5178e3d1ad628a441d85091946355c0048007191e379c02188fb179a1b8400782790d5e19ac0348a1d121a2a14040809b10720d446de802100a228d42bd85f111de1ecc0454043946217544ff8682802700046b58a29144e00146ab8009000e323c6f384ad134a278c05b807118822f34009829701c6243413c842d0d5e2a142e780810ba620e404d85b700420ccc02481f9099638a4006803b9462004402c40339ad600040038c8f052e09e407186af1c52379c50e80690d4e205403288390d122a146ab890c8063323c335807504fa32e465d89790d66087a014c007104e00340254011854e0042012c9ff0225004e0038c8f18820a5c13c8a31179a003c3578ccf1439003e21a83b501c500260038a2d000a02e4004800d1462003c126804b00ba0042004c031176e13ac0008007191e09e42168a31004a355c0098da7145602e40028e2b145a379c2848a291ad603ac3758c53089e148c35785cf005222fc04c869f11f202b405788151072002401089f1003617940398ca3199e00ea014c00510c600a2018c0011462004c5158a2901d6001c6478c53050e166c3c88033004a355c6b586eb107614246d380b9145a11d40028e2b1bce333c1cf80310002001c6478c5305d21abc36e82a5092a2622018ca1d0d3e23e405680af102a20e4004802113e2179400d812f00861bf2012c025005328b40028001000e00340098a2b14620e4c5148059055e0042012c00514462f343b08a311452004c51580eb0cde10d45168005000e323c667802900f609340068bb70f4a1e442cd89ff0d0e016c02f805880272b144ff8013017e03040e281c709b20312009c0bb145a02fc23a80c1039200143c880830172288c0098007000a28b45188083017211d402a86fc8027004c158870d0df6031a009ca2d08ea28c405f80050182288c062801306c60232009ca2d146202fc060803100260eec0618a28802703040e280bb0ef2071c1cd808f145a28c405f8475144e1d2c3288a23039200145698791010602e40098a310795004e50887c702ca014c06b80f3007e00941cb8401088a069c10c8012818f099c1b187c701a503165188a2f145210ac061c1c9039a28b432f89c50e6e059450840c1945a02fc4ff805a817f27fc05f8a29145a28c41728a1102ca195a05fca2d000a001c2ad40bb945a001400380330ab502e6002823080030004518406b818618ec03540099c5628b4265850300120122038c5a700e2051a05bc8e10fbe265c21f829f137902d623c84368167142408540b18042132a00cc1c5003102be2848a68815b23e408540919b7a0242053ca2704a620442fa404380861582051c4790355028664786eb061e27c411285e50a8220b44f487e4813f179400d882c813714240854095838a20ec1228a371455019671d8a2f145a38a4256806480a31bac4f88dc5081a16dc51a80510be2029c1078048812722a410840918366077c284890e811701243e581f880f7289c65285fa80f328ac21d8355003e094203acccf0af501ce0e2812c803f073403980a900f611e400f80d880cb17b414980498092019200bc7b1002d00b6051802c80e3026c049406f84960e32036c1c513fa2312034c6af032208a2014cc530f86))) (q (q (ReplayFast.packedGroup 5 0x1a0c157823100d2026c71488150012077401181e1026200ac00a8029003e105c4cb846118821452009c013131a086c322801c8027005c5e68a31003228ac514800f000e323c651866b144e1e946b58da7199e27ec4fa8d570ede019c2bd84390dd627c4009402d8002001c00289ff0006006400d8a2b191e333c00b8bcd146228a400786e104f235ac0348da71aae1abc50e890d194619ac3af809b1bce38a440a8011004a20ec4708043015e20e400580770152097447a83610d060abc1188a270012046c4fd89f5090e0c440ee883f03c200ac0988015005a000447a8a270f4a00645158a2900121f7c41d811b13f627d456289ff10fa21e444d889f003e26344e0891d06e2019c33e85a90eca096443288dc805b12fc014804b176e1fec2df8c41089a2a242308c52805336f47148ca3144e00243ef85090002001c6f380310dd6015c71e84ad005e12dc26880490a0e07e405080b0803f227c51380090fbe238432d821b043e19142be400b945628a434182af000a001c1188a3111c220ec00481410c3e1b0c09189c1029a196c00e8487004e07741df80851c7a12fc005836c803b002451587df11c220ec00280070f3a250408281e510f621f40fe401b999e00040038c8f002e2f343708279146200645158a29001e1abc50e80691b4e00146f3801d000200645158d6b1aae333c0038c8f002e2f343708279146228a400786af143a24340348da7000600146f3800d003638a454280b3102a01940578838803b013c04d800d1c52205403280af107100665148005000e000c4ff8a310156004421d8a110079005e0018005000228c400380191452007405580111422005c23c843b00660dac1aa805900aa007c474809c802f0014514800d002e2edc5188a2b005238a46ab8ccf0002001c6478017176e13ac13c842d073e28ac6b580031452015400d85d3003a23ec0218da71bce1abc50e890d150a026c40a8065015e20e2006c007001a00ea014c18f076a113a00bc001146200645148011000a000c00e80090ed21ea46678ac513fe355c0038c8f11ce164404482af1ad61a0c0198a2b0036005c473801d001228c40028003003228a40088089006600b451582410ed21ea44fd89f5158a19bc0af817d0f2203ac41a8145083e239c004811b0cb20f0c221869a802f3104014829704f210b41cf85d3006a1c74311800111f628ac38e861711ce002401685b5007216f42e080170c86196201ace291b4e28ac0008de7092a1b7450e890d150a026c40a8065015e20e2019c0070876248200ec00900321da44288623107628ac5148003000a28c40038231002210ec3e3801d1242) (ReplayFast.packedGroup 3 0x28ac4708005134e018404b802f0081002e5148005001a289c00d8019145628a400487df11c220ec4ff8005046200943418043055e23d40168941055621ec43e8013000228c44ff89f513f6333c00b80191456369c004811b145235ac5e6800f0036289c3d2802510762b14470804306c223d40018007191e1b8413c80691aae1abc50e890d194619ac3af809b1bce38a440a8011015e20e40058005015200b44a0887b10fa00543ef82ab04ba36f434182af0a1204c40ec8cb90af61bac02b8e3d0ed200bc31180a704c615ca00ac001000e001403b8de71aae323c5e686e104f21abc50e890d194619ac3af80af1072)) (q (ReplayFast.packedGroup 2 0x9e400c8a2b1b4e046c41d8a291ad6003c03486af143a243400d800b038a01bc248804700da009c714848708e2021c4a08463009a228454280b3101e20543e5823100221a0c0218115055e0d8405781410f8e20e42f582bb096e314c0068049132e07e462084cb1512008445f88ce801b0024304849100de) (ReplayFast.packedGroup 1 0x65a00045188009000e323c6f38d57000a27fc4fa89fb199e000c00b8bcd0dc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008806000080080000000000000000004004010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008806000080080000000000000000004004010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008806000080080000000000000000004004010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 86, 98, 175, 187, 205, 206, 215, 219, 234, 251] 0x800040008806000080080000000000000000004004010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
