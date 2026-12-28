import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3346584d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d432855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622bc48831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1be2844f897) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de37c678cb)) (.fork (leaf 0x1021c437851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea35462855)) (.fork (leaf 0x14624c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x72064)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x15629c51883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xbf57723a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622b45588d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x102a03) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb6565234)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1962ac45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x19222424809)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10f1a5) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e25c4781f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb255d2b8)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17e2dc578a7)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc357f23c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x85)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c48821) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xba56d236)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de39c678c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xca58d240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45b839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822c456891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1be27c4d897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23a473869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13d84a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de344678cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45688d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a626c49883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62f45d89b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43683d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e460881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb8569236)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e29c4b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc8589310)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b435865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b45588b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x101153) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e43b869) (leaf 0x12b826))) (.fork (.fork (leaf 0x102145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb4561234)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2ec568ab)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1722dc59897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x10616f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x20220430841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x4f01e)) (.fork (leaf 0x10f1b3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1101a1) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc2a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c51863)) (.fork (leaf 0x14227c4d897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x121812)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346288d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12223c46889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c4568a9) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea39462865)) (.fork (leaf 0x1be2844f81f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be33c6584f)) (.fork (leaf 0xee1d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc5588f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x79072)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c629c51883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c69853)) (.fork (leaf 0x1021f43a86d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x2023f478881)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c718a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11b806)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b22844c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3946686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758730c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0xda1ac3284d) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15e2b45582b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a228448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x104177) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x110a1f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c6785f)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1ee39c5b8a7)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12620c09803)) (.fork (leaf 0x16a2944a835) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc3d802fe)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be3446784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1da2f45682d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f861) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x1e62ec59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc56831) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c668cb)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xcb58f240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722dc54839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e22c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb155b2b4)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13583a))) (.fork (.fork (leaf 0x104159) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2d452835) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11e88c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb956b236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ce39471863)) (.fork (leaf 0x1b627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x120890)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b634c6585b)) (.fork (leaf 0x13625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xea1942a845)) (.fork (leaf 0x17e2f45d89b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a844))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb5563234)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1722dc5a8b3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15626c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1322240c809)) (.fork (leaf 0x17e2dc59837) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f88e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c43786d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10213d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762cc5589b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b23544a855)) (.fork (leaf 0x14622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5d03a)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16629451883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11d80a)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234466891)) (.fork (leaf 0xf21d432835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39471865)) (.fork (leaf 0x1be2844f89b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4788b) (leaf 0x131832))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea1941a825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xcd593242)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da344668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4780f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d432835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f88f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5989b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7506a)) (.fork (leaf 0x16a2cc52835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x16629c51883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x16625c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2ec5989b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e635c69893)) (.fork (leaf 0x104a07) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2cc51833) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c718c7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb6d66234)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1722844c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2cc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758723e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b435865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63d479873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45b839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635469893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xe618c29833) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be35c6789f)) (.fork (leaf 0x110197) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1de39c578a7)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c63897)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc357f2fc)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3446788f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2b44682d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f821) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xcad8e240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c456831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11e80c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021f42e83d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c460881)) (.fork (leaf 0x1762dc59833) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4c821) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x120810)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215429845) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45a899) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x17e2ec578ab)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12222408809)) (.fork (leaf 0x1722dc4b837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f80e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c658c7)) (.fork (leaf 0x10a16f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x12622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5b036)) (.fork (leaf 0x1722d4598a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbdd742e6)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d439835) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc54831) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14227c4d88f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x121892)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1942a835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622b454831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc5388f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x1722d452835) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x10616d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1da2b45582d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0x12c828))) (.fork (.fork (leaf 0x101147) (leaf 0x2023e478881)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1822844f899) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb7d68236)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3282d) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b4558a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x20230440841)) (.fork (leaf 0x1822e45a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x106a0b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1be27c4781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11a804)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1622bc568ab)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c69897)) (.fork (leaf 0x13623c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc4581300)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0x10416f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10f195) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235462855)) (.fork (leaf 0x20220438861) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4e01c)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba36c668cb)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d416825)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xcbd9031e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f22e45b899) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622b448831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be27c4d81f) (leaf 0x139842))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc4782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2d44a835) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2b45288d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5)) (.fork (leaf 0x16e2cc51833) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f891) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc9d8c240)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10c145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10915f) (leaf 0xb5d64234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2ec5a8b3)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19626c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x15222414809)) (.fork (leaf 0x16e2cc53897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc658523e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x18622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x16a2cc52895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c629451883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea19431845) (leaf 0x11d88a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234466851)) (.fork (leaf 0xf21d42a835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c457891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea39471865)) (.fork (leaf 0x14227c4b88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x140850))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcdd94242)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c432f447f8f9a236223ec8e116e6237a23bc1ab1575116638a844e88af1dac3b68ad088ab21745b8886088a32adc03d8223016d113e436886705c109b613682c112f225ac5628ac108e61172225c4eb10da2082224c93d128e2b42221c49114fe2aea21cc8e908711106498892b15a110fe1bf8365087b0c4418982be8877299c3e389cb135d09d613a88c9087323b417044338cd22d4c33143b987520ee45608a5f086510de06c80db058d10d6530846088671edc4df898a884f221c44582c0884b0dfc55b4405873223a44714275957e231413a88c8860b0c2418282be87d32adc1c2807101650c36187830d057d0f8e79f8f4e867f0cfc6cd43dd867e36621edc33f1b2d0f5619f8d9487a70cfc6c94301860232ca1e7c30119610f361808cae878b0c0465643c3860232aa18ec31d19490f0618e8ca2877f0c7465043bd863a327a1ddc31d19390c861908c86874f0c8464243a58642320a1d1c32119010e861908c7e867b0cf4616439f867a30aa1cec33d18510e1e19e8c26863f0c7c6074327864e2ffa1bec32717f90ca61948bf086370ca45f7431797c20c5c18d8bd286e70c5c5e74371956a15421b6cab10a690a9655982a4852b2abc14a4293955e0a4a088caaf02210dae3348b3f0ccd00ee55b803b01650d7e2f5866686b719b42ea863e86ab16b42d78ad086a72b043da89bf13190d463da89bf0fcd0d161738531112614aa1a0c0cf15710cfe6c780011b210cbe43e888115a10c96038806882b7056c320432198f60ba463e431d993217dc64d431999122bec6454303996a185465b4301994e0bd4654400b9862002c19d833d18c60c0460f8c2d187a002c6328c4318990c0662a8c53182a2bcc60b400b867e0d0419e8c2f067630841978c13064e3014192830306320c74190830100163d347a58b948017002c5d1430186022ec2190c32117750c7618e8bc886330c645ec430386062fa2192c32517ed0d066188c40867f310c6284317862e2ef41728bbe862f0c5c5e0433d98460bb4612433b863e0cbc608431f86760cf418f831b062e2f8c5f28bdd17a22f4c5e68bc102522efa19ec32917e50cee1938c00865f0cbc194832517e90cbe1938c0286532fac0018bec864f2fe41738bfa864b0c0c18f8be686070c641818bd686330c7418c8bc6863b0c8418e8bb886430c841928f4b1e922e4a192c00b17410c861808bae863f0c0c18d8bd486070c641818bc486330c7418c8bb6863b0c7418f8f491e8e2e4218fc00b173d0c761808bac86370c0c18b8bc286070c641818bb486330c6418d8f471e8a2e3a18dc00b17390c661808baa862f0c0c5d9831706323d0c7a08b8a8633002c5cc431786022e9a181c303062e3d147a18b8c862f002c5cd430397520c065598ba480172abc5cb400980122cdc00542ff80122cd400542fd80122ccc00542fb80122cc400542f780122cac005400780122c5c0054005800a2b8400342f5800a2b7c00342ed800a2b740034003800a2b6c003400180022b6400142e980022b5c00142e780022b5400142e580022b4c00142e1956a2ac456642c795662abc56542c195622ad456442bf955e2acc56342bd80162ab400442b980162aac00442b780162aa400442b580162a9c00442b380162a9400442b180162a8c00442af80162a8400442ad953a002a155ca8100150a76500800a8513258c00542858fca001a13dc7e3000d09de3f0800684eb1f7400342738fb6001a138c7d9000d09be3eb800684db1e8c001426b8f42000a133c79f000509963cd800284c71e4c00542558c12001a121c607000d08fe3028006847b1804003423b8bfe001a112c5fd000d08862fd8006843b17e400342198b8e000a10bc5c50005082e2e18002841316f400142078b76000a102c567000d07ee2b2800683d3158c00341d98ac2001a0e8c55f000d072e2ae8006836f156c00341b38ab2001a0d3c557000d060e2aa8006830314a4001417b8a4e000a0bcc525000505ce291800282e3147c001416f8a36000a0b5c517000d05a628a800682cf144c00341658a22001a0acc50f000d055e286800682ab142c00341478a12001a0a1c507000d04f62828006825f137c001412d89b6000a095c4d5000504a62698002824f001c2688004824b001c26780048247001c26680048243001c2658004823f001c2648004823b001c263800481f7000c262800081f3000c261800081ef000c260800081eb000c25f800081cf000c25e800081cb000c25d8000819712bc00440c989520022063c4a70011031625280088183127400440bf89360022058c4990011026e21f8008813310f40044097874e002204ac3a30011024e159800481230ac4002408f855e0012046c2ab0009022e1388000811309bc000408184da000203fc26b000101b6131800880d704bc002406782520012032c1270009018e091800480c30484002405f81ee000202ec0f50001016e04d800480b3025c0024057812a001202ac0930009012e048800480870234002403f8116001201ec089000900a602d8004804f0154002402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2ae222ec45d15891e3e10a8abc8b3f167c55c478d85ce14aa2d1c5a3157116662cc8ab88b43168455c459b8b362ae23adc75b157916762ce8ab88eab1d5455e47518ea22af2259c00909650e9633989dd0c790e7656089e308f61652194c3a5073a31c46398c6918ce310c55b80e118a631646238c3106510e761ce8c43188e30c4194478b83161e0e126821a8ed339442b38e5285930b2416782be8e9f0e0c49783668e9b1a3c21c47479572096402680cc8e77339c33a8ce88e7325343f588608e5b0eb415f472b801212ca068c0d11571138e17287ed09fe138a1afc66d06bd1c9e21985e10ce20b8238dc90312122b4238bc40715851a463488bde8ca7194c78947138ca63c421cec39d18bd19463288c0a8c6318c460c470f957e1ee449d88c48e1306fc57e81c28e072afc1c187b911991bde085806b03810be66ff82f91c0118ae17383090c551bb669b87031a711bae72888ef1ca51a063bf84f50cd10626340818905c2001416346e99aea09446b946e79a8a351c69b8d391a562c5469146e59bfe21bc70046db8dda2aea368c77f0ea11b1e2b98750884b1d8c3a9403b884a00ea35ac43d08c91ace299893b0c13113c30482e08d6323ac4738ad08d5f2adc05d8ae5016d1ab621881390815095e274881c84a31e0c55e825104ae2aec3c68ab88d532af411382108d4706bc0d682be872b0e4c1ca8ab90d43152c2cc45058a0a2b1234fc5f50cbd1a6608785828677055c0b4881a86430d0c4778abe863f2b041d4841507bd0c7617284e286332aec2f686fd0de10c06449888f0581002e18c869906020c741938c970642002c618831f1872310c625400b98860cec6268c61001631e234cc30319810c666698cd10d320c646614699864e324c1e083cf074f0c0c65f4327874e1a641ce8c61064e0cec627469998ee0e7462e8c5318aa31d46348af518cd0e761938c4318950ca618b8c34864f0c5c18f8c3a862f0e7434c869f064e0ca434883168d3f194460646998c62306a348cbdb0a062f72346cd81000e360a345cdbb000a36f2344cdc90fde372a32dc65b15723a041cc8e828cb73a044ac8e828caf195c5608ee313ce3b9232bcee308323b92329cf0f08f63c321cfcf2f05fe3cc219ecf3700123ce219dc31f187e0cf4318833b183d0c7e1cf86530ca20c7a329c631183919466038ab700fa3022324cdad0fa236ba322cabb0bea1de437a42039a6e080c69c4631982a021c60b462d9bf238347078dff1c0237cc5928dea8c5701cc034462985da0b1a312c7b71199182e2f586648c131ecc4124607927224dc568460588f6118a301c6ff0dfa113a300c8710c010fb676383ed1d91180643b82e083cb17dc04386e903c917fe33185e102d60b822fecac1131a2db44c745fb957206dc0fd859a8bf3177c38b84b88bcb230c55f45e18cbe088433145df8e321c6c22741ed83da2aea22fc45f1589177655c85730b8f1dfc2cc423d843a08f4330447b88f62b122e2c18d031e0afa2e1c40f08362b3a2e0c7cf11c516fe561841f027610022dec237016d16ee0c780688b732b0420b83ab07bd16de1db83b5057d16d6208841d159d16ce4ac8ab88b5f2afc4648b6d119516b655c859d034e16622d2c8c5157d16564c48ac0895f238c25788d883e707cc163458f8ed22adc1c2858b80f602ca2c4c9f70cbd161676389c31d910a2655f82e10a5e10e4465426384c60a245684583837a2bac0e0441988322b0a2c0cac3080e2c8c200457d8d1a1a24568457b8d161a4456845798d4e1a942b4c7f10581159e47f88f905c115963878ad08ac727144e58ad0805b00b455b456199da340a2afcd3703ee34e22aec7cd0ab7238c5a188dc81a7034c55c4559957a18443ad4557919a2afa2aac9fb07fd15461d484a48a9f1f3c4fb84aa8a9b238c5a288e08423084455e43f387e62b3a29cc5d10b910ffe56183ff165a100a29ac3ff158514a677b82fb1df1149e58882108a4b174416040d59572093406a44af836e12ba291cec71d9227444e982e08a432ae412c80d48a3f035455c451d85c21ecc466451b929211f2067cab915e2033a28bc367164e0d8a25ec4bd1585021e043854d157114567118e388a273a3417b8e8e8a173c64285451196521182287c6f7157514361d4845c898b1314791450b898a3c82269c4d3157d14264de89bb15a1141e32386510c8114162318b0f08b51386270859e84272af41098b0d041d138659d85a0851f0a3c3de8ac089bf18ec11e863889bb175c17044db88f2064422f44d98f86238226bc69b0b91135623c845e898729e426144d3866a2c7419b44d18c221dc4267c66f0ccd1336337867315a1132e4ff83fe8993218c59f8860898f20745ba881a898b3c7417e8f1e898717d4376418183020b02260c94511c112fe55e81a5041d12f64f189eb15820ea420044bb8cbe2d5c33044b990d221ac56842a58fa60a9225bc1fb05c112d631c8b570c6d12c63e48858894b2b140c884a4895f0a1417044ab90b62dd442c44a984262af2253cb4d094d09d613a8abe894f174416087e90f5a2072252c47508c1083e1078abc893f1dfc3aa410f821e17745604087810e153c55d449d87522b1224dc2e1089e1f0c430449989d619c4320449791b209c446f4119957604640f6448b8d061a2421c4489957a088c0cc82148903) (ReplayFast.packedGroup 6 0xafa466cac115a214244ed879a91971dcc3c28508919316b42ce81691149092e125821a918f186430b82c0918b13a418e458b805e162a461c10302661e7a460cabf0a62297c45e41e9836607a42cf48bf8c2e14e245ecabf0f721f7a45dc2e1089e1f1443148b795821e5c3cc87b50bb20b82458c96912d60b02455c7ad0fa522a60a487630c2a1d6a453c415113514fe29f86ff0a1e2d5437948a192d22282452c9bf13820b82451c2c3109d22863d787a49137100458284088e5b0eac396458b956e08c42c5425b848a096c5674897805e04dc0154895958a11e40cf845e89b7136c56248918ef62aea444c795110706ac0d482be90ff2b1423a819d08b921de55b823100de02ca438c11b0f3d214e03d8330909f00c40a5802a909b15ac3c64389871224ec55f47e385a20b4c15f47e189721c14227426b8f921f4a132c26504d626b23efcabf125e16923eecabd0c221d8c3ac4635957a18742bb87508c4f18d431387588fb73aa475e43db9d3a39e41ed476d9caa399a348ce2d1c811a367028e1a8d13376c6f7467b9bb637d232bc68d0d11194e69e8d528c9334f46ac45538786349a26bcd111a4d128e6888d2c87770eec68141898312337a250ccc719bd0f4e0c48cd8877f331c66c438789420e1c1df83d31b4912863248ddc870f12841c387e31ad5128624a87e11aa9125621287df1a7d10961e187dd1a510f0e1e187db1a250f0e1dd86911a090eee19283c319dd0c960c483bb19b50c0e1738013061a0c920c4c3a1060633220a6c149157a0534212406985ce01c40d18068830f19ec0c3818887c7186c4b582e90be2174c26b42ff8eda0bfc49c89e914ba2a62130ca950aa5044e130811286e7128c24a434d89460d32154c4a305510a662508298862f0c5c62c83730cae31ba1d0c31707420f8c62d45298a52194a389c5290e251a2e345871290933b0c76a48479d8a3b4a422cec31da5210e7518eb490833a8c759483f9ce218c241ece4d1cc520ee7278e60906f393473048359c4638ea419ce251c7120c66fd8e10903337f470848179bfa384a40ac3d51bcd0cfe6af833e9017358419f48099a6a3522402cd331a911fee69a8d4a8fcf342c68e400b801633ea1e7c00b19f10c5e1e78317186d0f3e6198c48867b3c9c19e43c19e4a0cf21d3cf251e550c9e1938ce286fb0c9c670400b864e002c672432986fa332a193c7e7074e0f3c1e08329064e32523f3c37d199d1f961be8ccc867b3ca419e44c59e361312329cf0b0ca51c4e78486528dd33c1438945299dc214a2345cedf0a51194676e86508cb73b6c32846319cfe18c21eece7d07b9144e73d85130cb63a1a289c5131d250f566d583d4879b36a41e643c59b4e0f12344cda3077d19261e986890d1636843248db08d171a2c6df46898d12373219fcd71067d0ef66b783bc874735b41d1468d9ad20e1a1e9c7e307a61a346b386e91aed1a363468d848fc735443f0cd3b0fbf34943eecd0f0fb73404348cceb0787335c1ddc30319890e8663683728607195c18183c30776323463583a086070c0c65c465798ae0f8e6198c4486372f3418d439f97960c6a19ec3e3067a0e7c79a433d867a3cf21f1c3e30cae0e7c7994657867a3cea294c5291dea195c77545298a523bfa328c6511de6195c77446518a523bf2318c6310cb63a2a318c5131d2d0f761ee865b1d110f762898e9487b70f6c32d8e8487b7144c74843d587aa0f6c3248db887b71a2c6e343d58d1237521e6c3cd07aa19246db43d58d1637121e6c6891ba50f161e283cd0c9236d21e6c68b1b850f163448dd0877f0efc1e286491b650f163458dc0877f1a246e7433f867e0efc3748d7e877f1a346c643bd87ba0ef43748d7c877b1a346c543a387b60e8c3748d7a87471a346c4438787aa0e1c3748d78870f1a346c3437d86fa0f341948c91077d0df61818cbc86e70dcc1e283bd0746323a1b9c30319750c6e1c386310ca20df418d83730d210ebe1d7896d15811f6677689f91ddd124624885c08b770b9c04285ba81fb0ba40a2811b01f91e9600087f50f961e92381c37b0e0514ae173852f0a55182e336860a8d8f0b9c03780688b672af43bf86c687331f641cc85b28fb324341b447d785ce02140344589809a140c2c4453985d214e223bc2e70b75116e5628a7b14f211dc22d4351800a0d421a2c5750d3a0d1210acabd04222c0c10a446188c22b12067c0cf01a50276176809c8fab1184562479588b62b12231c46315891bd637a8aba8de31bc455d46f38de62aea377c6ef1575001e003879486630cc455f47d380021e9217dc2fb140d1f464c58ac085fb0bf454247c1800a1f9a256c2ff095902de05b8ab68eaf1d5c55e47538ea62af23dec8cb157d1e9e4638abe86e3021c1b84279800209e23d1c8c9157d146600185188f430bdc4b243df87be2b023cfc2e901f90cce1998abe866b0cd455f433986722afa19bc337157d183617a860c8f3b0b9c03440bb81762ada059c0b3156d02d605a8ab6817302e455b402b85ca00aa1f3c3e715810f861f08ac087cb0f94560413185ea04c2203c407158510062008ac28807100c56145c985d217220f3c1e7157509a6003826883d707ac55d440988122b0a3cdc98d15811e664c78ac08f2f2644560479385fe2a62004c009153d1d663ac8abc8f23261c56040cd819a))) (q (q (ReplayFast.packedGroup 6 0x19e0dd8067037d2b7e280859c942b037406f8ace8a1b2b14239850c912b2b1450a83b7112a16da50acac508f21f54231819d06192256186889487430c5c1d08a9318a5284e18289a0931b15bc30c84fd118920fe56087ad07391f9623c8330893f15cc24f47d98fb2263232bca13107d0f6e50a8a1307b5144e5098512873f0e7c3f243879422195a18dc39f14220c6c1c38df4878b28441e24495873e0c6c24a8d58879b28441e64815942220521bec39f06f90ca61cf832883130c6c1cf8188864f0e7c1934553873e0c6c2a94425873e0c6c21243d386360e7c1e94add86360e7c24a8d5287770e7c18d83ba864b0e7c18d832487430e7c18d83a0862f0e7c18d831687870e7c18d83c31a591f9e00587e68d171f6434545298fb214a2389c7d90e2519463ec86508cb71f6432d4843942a210a420ca1510810f7650983dc8c63284c739863095b7285474f47bb942a3a82147c7bb051e2afa05dcab701b600d405d46d18da22af256cc14f02a20afa56bc55f1a892b5617088a50f8a26ca569c6a50d4e1de42fa8265058223dc096869e959b27e429a4acb81722b8c05b4ac98f9628723d1c7a716d21e8a563c091058d2ad63208b4d0c752ace5618431029614d2558c50113ee2162556cd37040234e2555c54311b92aa608785db03852a9e55e824d0f1d2a9618d839f064a1cec2b04aa38fee2a864a28928953f01ec03e85a4816b2adc05a8aeb017113be27784e506390be617c8df31bae377a19ec4c50dd2142c19e4a9d8dde2d7436d4a438ef61a9c5214a9b8fd21fb416042158446085254bc07b156d0f3e4aa89450a2d002e1cf83cf1536335454c8a9700152a6e1be800a953305fc6614a1595863a641d78e9a873f32240878c8a86370c6c276839e9423284450a8abe9427284c55b433d9e5a0cf254bc329064d258e4b18abe952b15b42a2878c8ae315c427d88c4808b0114016802a952731a40708c6684e709cc4da4a8f809a253455c4a8d86f60dba544c56d0ae20b020d1c92f034525ce4b98aba950f013c5424a7f94fe118a542c02f00552a0e0a381670b3504ae09581290b312a062cf81430b3129de129821293cb279420c4a7393c6176c25a441988322b02019c033005529c633685eb0cc109ce13989ac8b53119c23245a78b52169c5684a6f958604fc536c417080129ae33685e90cd129a633685e906d5281e2278a069047208c4124a6590da27aa531c54b0df12986042806886b719b42ea835b167219020e3c47b0d8e01bc0e381be94a710345674a518cda0b824e5c8d91396238c0db82e0949f19bc3314a4d8a962362525c2e9058129267688eb71d75291e0e581830b35291669b870d1a71290e2a286da862f310c18b4a4189da02ca51fcddf1be51a1e673868719d128f605b8029016505fe673817f19d128ee21c855b08fa1f1c2a082e0947323642a382c0946f17ac4da82550ccd28d6476854111bd28ce7558eba8e231c441704297957e1eec557829694131a7c2fa8a089463343468a4a2f957617a433382430a1d28b655d85e90dea28ae1218666945304340dd4a2781b62ae2512cd370e2234e2076c0ed058d288e08683e494431bcc11286da943f155c0ec85a4943b1eac3e941a38f7605920d0c2a311b1065e0d081a3057d06560ca8197057d286e041809c943321745b7885e93d713ac4f5881e942f173c1604a159b3a0a3c6cf4a139cea0e2473b4a119b3a1eec6cf4a0f91c606dc46c4a0d8f72264a505c22b043e2b3a2e5c5cb0b9128260a3866693ff1bec4ff4a0785c218243d988239672208a502c501157117662ec89c10f211f8655d86fd0fc103be6348c6701d603bc1634a038b920b02500c42b081a102a4ffc70115a127f67248e5c93f71524160494b95860b2c4a549db85ce0afa4e7c051112d0a8e151827882af055c09e859a93971f0c471827710c527264d289b98872237a4d5c24d097d26a622782e10f86218a4d2cb450a8625ba4d0c37b06c9056631c81590c7d26764f1844a93332d2c31d49959d5e264675f8ece931f0e4c1b1432186420b1a4c6c68b0cb6131437483a70a160f024c5c15502d2166a4c4c4ed098d261e37f82e0930b0da459083649307183c30982c091373454695482191362b0a40fc81f16d220824bec5310f1925e6280854e92ef06dc2a18491157512de55c854b11be125c25b859e92eb14cc46749738dfe150c379496d9572254c4b6497180020b024b7c43905c21f0c471496d9572152c280859892cf165411f879682d713ac40f816b0c75139e273831c92cb2aec2f486fd0de9168e2d18b430b3914763dc8165903a05944124275957e09d421c85330a39258e21c82e10f661ef24b0cac3027e257e56184170b012576562819912b711e422e46ad882e1ab24accabf0f72297c2d2494b92962b0a4a7c5470f19252e0a484310a6924fe214840d081124f656087b90bb60e72496cabd043e09043c7490d957617d42a58a790db522de56088a5116d14fe29f8aba92172afc52f870e92131d8c2ac49078ec6231c3ae47b193f2100a3d2c7b10f49240e16088f7063924060d581a90fc51f862f686f48e17113c38587e081e703cc0788ace91ff187c09f875091fb2b1423d819108bd1d5e3a88b590ead23ee0cf819d0fc523e64fb869e91ef187430d82c091eb187c20048f38276) (ReplayFast.packedGroup 6 0x2fc62a588e497df2b0c20a83a908112fb620f840297d701f403d87a696e726cc5b989b497d3043c086859497cf07442d74be5828a052c21e4be3871a0dd41b34a8f828204ec21e490d95761e1c486480b874635046ab47058e0a18321d1c84307450e1e4218386877b210c1de46619086202a19fc843067d08ee11d866090bb140c0288a8f10b92656026802a88df11bc25645798fe615e2419c2cb08620ffa316cddf1bf218b440b8e21106638d441b8e4916ba39744228b87132a1f62518cd450dce1bb45184ae18952149c5704be1889e1824275881e915f076445a88af04ed0ebe1d78ac296e313e45b84bdf888626ba5e9ca790a92015a5c2c5eb0cee199a45cc8b9170a2f4a517cabb145e2d14516468f99ce1a3c6744bdd8f8623a42a645e18a021dfc2f0487b9bfe21ec7004bdb8abe350200ec159003a18fa5ecc8ed030623824b6c96d0f0e2ae25ebc471095922e645c88b50f212f563fb84ff10b12f4e45c88b50b292f464d68b85135d24263498abd0ef206045a48908979f23b40c188de979b1e1c2fa86f8955f3b1c76489d3155d2f2e3208bc9967218fa5e3c5f50ccd2f16338836a978728d44b74bc18ec21d9c568482b89f219c433145ff905617fa5dfc4391736150c23e4bbd8a8e166200cc07500312eee561841f027e16025dcc1f503de2b3a021c08300852ede2ea86fd0cda18325dac2510ef2122237bc0550dee0b1a052cab90726013c01580a50681210e6b282371ac50c9e421832716123372193c32719e92c266738ce916123352557cec7155e3b225d9c30713412ec656085db0f722ebe3c88b850b2916c62d585b105c12c2e03d823103762c2c0dc421384a2086c109818b11212eb61b7838106ea2b3a30fcabd0ef2187c3a84bab8fe6139a5d4cac5061a256a543c141150d2dae56087d116d61e622a8c551158902762b5856f0581015e46c8b7911b5012e4aa8362807b012c02b803d01392e9e0a4821a8a4f2af429384a8935726ac55e4ba58f560c043e948098a022022125c18b04952e8e3368ba18bae18fa5cfc94912aa0d9a5cec07b03752e6e21c82e10f8e238a58acabd04460842404c7870d3d1fee40487fb1a6e34e46978d23162a3482508c5b70f29232e1118199043521060d28aa685571654155879a82d305a40aa85a08f772ae446588c88caf195c3dd46318c621eea1e2c63110810e8e1d183c486fb0df467a4843864e33da3ddc7bb1085144e3dd8eb087ab144c72a8e6a879b0f3450883d51bd12e661e68de495b70f346f145138a262b6a1eece6f07b9056e276815a846f08dc55b40b9956e036c05c4853844605241254613957e121c42945718c2615c2564c7e915911e964b487a4972f242455e4afb8d3a14c4426484f858a213a453cac30586229a228cab706f61142181c00d060504de02681368adb22742b6449f89d2127a557c3f715f51e8e3d18abe9487290c55d47578eae2af2450c69b0b9e185c2e4488f911e22821b6c07d06d90a4e147829285230a3c557829089430e7c2504b959572020c0684b278d2e2c9a5c9c251049a2a7654e8aba972317dc2fa81ed049a2aea5c7c955128a0da25c6c279057d2e2e56285b708b92e2620a8400970f39b41ee4b838a02197a5c0c88b0a8e11f25bec251041d174e2e985c896ef26fc3e389b084e709cc1704b718ce219922f1c5e30b950ec61d883b3057d2c9e2988b2696cf0e4c1b74ae79572034457380d296bb195c4204137826e2a12574cb5d0dd62afa021cab901a22ba428f403d807a010c0df4295851e0a525b2ce5916c32b6c73485128af722c42fe405b99ce15ec674405780ae016c0df404b809601640df4a518ce229423a6cce719d21a1c3a64a1b8d4e1a94160401d84aa0b8200cc01f003a00640f98a1a96bb39441a48e52964b1d545b187528edb37fc5928e0087b71db41ed4b57957a18443bc87588ad31fcc2b44b4d957225342cc4b4b8de62d443784acb95962ada02ac1bb00aa07025a1cabb1a421bb459fcd2b1a810e8655b8c4307412cde32d89958f7626520bec03502fa057a50dc437143507ce0f881f2966b0c1c23c8464966717ac4fb866116b619922c5cab706f6162c55b4b319582175c2ca4b2d8cda17a43334b2b95762a0451084b68987130c55d4b29913222741604b27913a15243c64a4582a2003416280311489294e2098a528dcf351c3738d211a552c8e45289b489c3138455c4a4580560afa271ca45144a0b8224fc61309c50fce11b8223093e2af21f6cec71d920fb41f94afb87ea0b1c4e88afa93bf1eec75747938eca277c3c94b1996320cd2590c5770aea0b0219ccabf05160ce258fc07b00fa1f7a58ec08711b12bb64a288d88ceb19d42194339957e0ce45768332962f1dec36d4b0396062b02588c9b716a626c2586c049019d01f603e8ab6944f289c55e4b038fa22d343cb4aff81fe07c42c14afd8092034a57dc00305c12be63e687d295e325142a740378fba00da0f5cabb03d62bc40f34af582062bce11881ba95df041c1ef4aeb8fe222aa01bcab7006e0e1405c4ae5846e06ea2e0c9450b812b8e308849e8303060455e4ae184a21bd2527c6110c7d289e3bc86348fbb15cc5138ab683031de43ee403f868200fc066412f825e099c0c0494f8dca382213bc82502ca09dc170456d8ada253a3bbc777149d)) (q (ReplayFast.packedGroup 6 0xec46674ced88ea1172675c2a104f116ee03985ba99cb1dec540497d8a9225f2671c43909212b7656e838699c30aec1bf8c1a95ef2bdc7634cdf9a9a2f5a639c44318e52a7655d8a790ef22a721d8c31307611d76349875c801329d400443b1887a0ec40824cdb9a821922071c0e3157132f665e8bda96c32d8472c8cd99c7a3912662c439114a3314170449585c200140f943a3892a0e8a66bc1a5049a086a669c473061a3112668c8a5136d1a5655d85f30d2a1bc2667c47507621172666c86d09f22192665c255135d28a623a8a288fb33adc5608ea50b0a1f62664c561094532060918c808ca7154c2af8652998f13ec32f4cc58f8e1edc3e04cc1957629e42a58787153b17d454e4c4b9c16312a65fc43715cd32f63148d4085c70dfc171453b98aa0c5a077cc6918ce14ec077442188f611cc2d24239884211b411c487b84a6086a11cc381047212b2314c6ed1a450fde43d838687eb3b1c764852307ee0fd43144133937e1f144db41058266041265dc5131d7d21ee65386528ba71a542e948759bfe380443d8874929f253c6254cb99be632ba65bcc390abe350265ac2f5058d32ce6ad83bc93873b1c4e18ec8996333c46234187830e33a254ac531152932be7048c4a8a770bd42d8452b8a7614aa078c0f10b3d0d561aa88a487430ca41938c491a361b9c68b83a1077e1582656c19d033e0afa655cd57193b2b6c1d1862c952b1a5c54a4af7993a3b220dec1bd15ee06fa654c5611a2d30b66ad8c2c97071dfc5c14ca78ac2135a652ca2d0c11328e6f08df2994338246258e3084e7282413949b3914a26ca628cc51000a138a61ccd1718710cf64ef8f03067930e66908b431a5630e264fce4516c92f5e6ab83a2946f158468b8d2a867b3afc767865b067926461198bd688472b0423a810d08460ec41ef4273946e09ca3ecc84513be26443ec4c9d87ea0fdc1634a7794ee2af264dc43913520b842278b6f0f661f0264cc77914d1325e76389c31d91213e33685d70c79174e2f985d28bbf013442744fd813a0b0427e831c81db09a4074c0e901d906a61248340820b06a408244598bbe116264ac54108f900c6018802a871708d41c58bd68f17088c3c54bab89e22eaa577cac108ea2bba649ca5d14ae2b42648c2c115f7151c57d4c8f8efe1b445af8754991b28ec51a81210e4d2e565ca8ac09917258c5a0827499130e042564c87891a11ac3ea468d8d121a32642c5ad05c1320e34a86970581320608e84390a82146a63fc8ed0f4531f621b80ce97ff2b141838bfe93a31f1c4e840098f020022107c193041d31ee07f811698f3041c3cf4c7783321d4a63ac5ef0b912f0e4a98bc298e7021c02b4c7192aa25241b1472786be0b8427a872693a327444d74c6f8f8e156a555c8ed155531b65338ad098d711ec3ea4c6593a21f0262eccd507a63172631c88513910a2614482c084d71ebc1354c618a8e015a62fcc311575317639d856098b7255c0044c5983de07b2613cac10f6e309a3e9c7af0f961f4a62bc5971475314669b82011a71313e081879e82cf050c0b3866292b72b14183895a989b0bb417045a9891a16a2020c02d00812cf642f8b3d10c5012e4a2804a986b2744170487590ea0b82619ca0905c130c63e789530dd3152c53c80568a171ba42854aa5958a119c24687d490e3119c2368ace874330c41d0462d90e230d43164843986630c455247d9986a1f62346c8710d190c6e6198c3110860c6a24acc311866125241ac871106914564388514831330c40c44553986230cc2a94425986230cc21243d398620f4a56ecc3118662b721ddcc3118660eea192cc3106490c5e61883168ac330cc2b043c3986630c41e147e798661f9a005cc330016342c68f44c5986a1312285cc350a15312e4388e1e989330cc6844c479866341a2fcc8711c4111662fc845909710106020802a988b2b142318b1308b9310653d8056987f17ac4e08b72930f1bf44c34b95821a11d41ef40e3848e038c5ca4117822e1e7a61ecac1158a119c23180b107cd0cf661a8713067908662af8d208413082410c859498772fe45cb4c399a86343426b41fd83fa2b3a324c649074530de3dc8bf68edb1db46f54c359e2a29ec78b48719c2a21c470a888d1c2d21c655f830b1c2d1b9e69886e6840308040ff82c6820b04144384c3399fa064c67f4ad79586107c41046ab9576348c6978ad683372b14239830708b9064e0cd8abd0d56064c55d4c2f958a0c1c2864b2f958a2cbc3ca470983e61c22616c3bd15b530ae4ef8ebe98531fd43fb82c0888311042ab4c27958226fc3cb48f3828223ca612c653070d308e3968ad9080109ee56089bf160509be137827b16213086686855f1a2a2cfa60fc24d027e089c10d4285875211d4511427184e20a145884c1d8f8e2c44142855a98370e4c1b34c1998622ae462a8a9306492dfe46e8b7f11b5305e4f28402982b2b0c1d488a698270b0459487d29823156c1b888dc981f0c541b14c0d810e0332605c10701f9302661883a097b7345c6958bda980f14044a98864980b25344324c0395b637da600c78115a12ffe23983a90a1a2c4c2314b37970e2cda5feca15019d288e560841714452fee1bd8368965f2cbc22f4bf98d361a74160496195860ea44b04bf7957e24bc2ab4bf585ce0b025f9cabd033611722b8c7f30ae1) (ReplayFast.packedGroup 6 0x10c4442894904121dec2a5885108ea3054497894b0a6a10246d88be513ca248c53f8c4508ba28d446f8193147121464a482090a960b2c147843115822a8c2b989490412152c165843106fe14d45f2850516ce110c047885100ad2a8e49789e30a6a2f942828443105e015a51cca2104ed08264a48885059615cc147843115760644429832d15462aec0c88d97041211d46058d5a84132aec1658191065a25244428573051e10c456082091246244429a840917ca18544f285050782110c64085a50aae22e42e885d7173613bc44787cf147108263bf8208954724bc29a840917ca18544f28505188a110c23d8475146a16942ab8ac111d6239c45c85d10bae09dc5cd89230ad213ac0b8881b0eae1d4c440878517810826218828f05962aec42985730eae15cc3e78ac1111e22146408191129214d42048be50c2a279428283c10412110c24888d90a8e0b046148aa309de22946d34db18eae15e44944daf8a122c0a6d6cc211986369264ecda51a321aac6108c9c96f72dec44983010ad2095a1aac9bb137a0d526d5c67910850446033811103752fb609c8bec9b5308dc059432d865a0c8c22e4da7958222b421c8b3f8bae1e42448c193032222443ab441b9a2a2cfc5eb438b88360e2a6d2c4a10e7632c2047c77b0d4101ae560810b0b0601ac1f2408d811a023c1794043957203640214d9993ce10220f8c1f11b31172e2f385ca9b47185429a4da188622acc6cd85349b3f0e4c1b14d9d9582048c09385d7003a1e426cdc145057d366608585829b2f01444514d9580a60e4c43782f29b27052412988ca9acf0ea42044d419a820ef267ccabb14f233e2693cadb1a4d13f655c877b09f92e9e3f58abb0d26359a0cac195174d364655b8c4318312b8655e82270d52064c5704d7585a635d26c7ce0d0bf1363661286ed19e5154e67985530dda3092101c2670405362e4f2841f1b131ee440e48278f72209a6c3c921123e1d42417c7eb105e2092346cdeb0dca1a320c3ca25155a061a6c2cb490eb1360e1bf83649b030dd41c783689aff11d40cc845c991310e433f86b087570b441d58400940b28145a64483890632226bec5ef1641303646f8b6f11b905d60ba8c0d153935ee0438ae69af31a8c09a4d7585a235d26bbc4f912dd217e227885e92cb11ec622490b95761de434989648dab297c48587030daa22e26aec19105a635743f14d75957a1a8c3544d739e06311423a87d8966b064459a497992a625e26b8ca5f18fd2ac63e7895315610b8e20f82e28c53192431483a29adf1dfc30d88f7013a2ef2171c03905c535b6479840097d310444f28bb917d2070a11dc79104aa08ea63fc53318fd35ae2fd8a470f4535a650f82770aad14be476852f0f450a2643382889acf25343bd853f089e22ec27b84549acb39641ee4d6393b226ec3cb4ad785862b5a663c77f198d07160e681c49ac32e646fb41fb83f61382681c7cf1a05357e0c883b70b6e357621e8cf69ab710f462247d783561f5a05dc2370175217e27c885e92cb2aec2f486fd12c925d647689749ab3113c4d484f91431355e17385b697cf2f9c3774d118ef2187427d869e940723dc501447188e234425a2cb450a1d2bae4588aeb0581355622184d49aa7279420f84170f2e165411f8276936b229445889b49a9723dc6a582c09aa317ac5e84d4b89fe35263bc869e9a8f15dc2ba8b21116234fe3d78af89a7b1a4c4c386d69a7717342e443c188f611721d3c3a7078134d62fa8d0a9a6717ac4d74d2d8f8e2f42634c16705c125962878b4512c9319e5a18bd68cf331a42d88c668cef19dc33c8ad089fb2ae42a58953025613f243dc2bb16cd04d6113813510f534a618b83be9a4f37dc692ce0d18912e3621e8b8c86ef0c1c1bb836489ab0c1c26a4d1f938212ba68ec03906fe02ca689c47900f606fa688c46b142903ce63480f318cd343e0438a9c9a1729e43e78bd0996f343468a84a3196d34267258e5c9a0f1eac2ab4d058aea33fa679cd0d084a309410c8adc99a724bc5fb8ba596821ef258ac8ed11c1080e0968a1a830b061413441fd9a6e34e410181fc830f061c673466389ea198a052c2cd014929163f880fb174920d655e819916291986008800f14890f3633083cc867f0cfc1e648158cc22052262c33f10290e9e26283a68bf317e441a4cbd8bf238da624c5f91c690df61be8c48864f0c9c62443bd9aba0ef2623ccf3188d308e6118ac2991f334c5624a1194222b12643cc8f15791f4e4b487d284d7221c1354c1f990e2b1254ac1a5183d22e645c8ac0906720cc561484190822af2429c18b10a51ade0c986b68c1f224c54a4105876604122e9c96b0ba50a161428ac08bc7183c2f1490992122af20adc10f02b526363f6898c98731a944b585f3117d0446087811097b732f461c465397b630e21c3c653070d0fc61f783f1086d242e1bd890a9a072ae44a98501180e17842d6844e932f265c7634d01860e2fea4cbcec9132e274c2574cff925e2a820d4cab9142a06a45674cfd9572285406844c395761a9c2a48779098532766ad8d57077a3272586cab901b62c3267dc77117091c663588719139a0bf22cec4f50b392c2e23c8b0a99f317cc58b44f1833e01bc0dd44e789e2139a67bc06f0fad33d623d84750e1e2b02678c30706f6261258bcabb0a962c5a677cac50322)))) (q (q (q (ReplayFast.packedGroup 6 0xf416341c1839a075c0e0457d831a302a229c5a1168e166a0edc2bf0b8a302a0e9c1db03a6160a205c6870d1e2e6a14ec55b136226b414e86b0848b091462c432391ce10e4275857c84af1fcc12b42f3959e2ee411681be80eb01d456242db8152019a16cc47f01390b5e4aa839316550aa64428974854b05246c288a8853f2b046cc8a5f0bb62eba14bc575164d0a4e3de86d30aad044e2b9811285231854419420993ca1022098c27508722e92089c6930ef622a2058c427192102ae0a58d9a80eb0b2c03a408d85b60b7c05a408b8d0a1ac203ac08b075210c403a8b1b081101fe05880c1026101d6089892f00ea2ae403f83230112014c147843107262f9404684bd052e082449a407f80ea2ae404583a9022624bc23a845d033e014c14784310726368403f8935167202aa089c08b00ea2ae41d482a701120c4c6d040ab8862131c4f2840881170b2c0458089064610c403a8ab900a6044c046829305360aa4055831317ca0a9417982d905ae26542db840a822701d41c98ab881572adc045832301120a4414d82a91582278c03a8ab900a60a3c21880ab125e044c55b80ab06ba022a089c08d054a24d2055c08b06460224148829f02262b044f180751572306c1898da117ca0c4c18a8ac1076e114c22385b70daa02aa16aced70cb5068e61c85750ad21bca045c2cb00ea2ae40d1808b1316014c21882d48657110c47e42d587262d9c046832b05aa0a4c10482f2931f0dfc5b3498b834601d455c82a7125e022c56089e300a60a3c2188393011a0a5414d82a9054a36543f588248afb15f431d41a383462ada378c6ef0de22d8c55d493585e61fac4378824919312342e148ad833e1b1a379c8851872351a0d1c07515720a9c6c985051582014c147843105960e4c5b38d99011a24d41bf882f051e110c0d1894504ed0cb62bb857515d509de4428ab911c6015c4768087019a2b9c1288259086e2aec17a8db1124609da0d1c8851572249448d81a311c6015c21c808705ea32fa153c2cb131d01d603a8ab685332b042eb89c10f3508261528299054d07a60c981990eb501d61658075075207a418983111b4107a603a847507520824165850506c6311422e844312aa0e4c55d81930ef6152c51086f300ae33e43e387cd03d107d646f8a2108722614275898b0706206a0f7c98d084d07a604e8a8103d101d6618807483d307a4170412d8a962a0453c8ac1146a12dc45285d70f2211ec1e08c4503262caa057c12d103901d67528ac104120b2c3758e3d1cca3c0c55d8d230abe06444298d4d115a375c19683af01160edc75b858519e2389c148829f022601d42238be5087a014444b8cc306520c9c0058805098a02bc52f8d0d0156346460d8d2f18a6351418b8cb31b4a2b6c6108bd71dae18b2057c2cb1c4e2f8c560858513c6375c4298d4d1d4a1bac732828f08622ec42ca80ab0d32306c1b381f518a60e4418b815c80eb22b4196808b04120edc6788e2705962f8c56085851d6e0ebc6eb8abb10a635340c88d231d4a1bac71e8e651e060a3c21883631b3e26144aa839118a60e0c18b88c9168e1dcc3c2807502d211ec52f88fd091a057203acc53062e389c56085851d6e0ebc4f18dd710a635340c88ea50dd638f41658f0308621b5405783831582278c598870300ea10e446a81ee91930824165832d1b3e314c18b898507060d8c1c88955115a33c47138be31582161475b83af1bae2aec4298d4d0322348c75286eb1c7a3994781828f08622324088847b14be23f4246815c91930824165832d1b3e314c18b898507060d8c1c888ad19e2389c5f18ac10b0a3adc1d789e31bae2aec4298d4d0322348c75286eb1c7a399478184310daa02bc56089e3051e09ec5988a1f05c213ac263416996f22b044f18595160617942e8807d084e0b9427482bf103a206c3ce812d010e16840b481cb114907be2758169103504464438ac113c6165458185d1084e0274274881d103604b446440af88f623f4246815c8157014444b802b015602bc088415d8abe0e7c1938d0d1a3234bc6a28cb315b6002c40284c51dae18b45eb8c211b4a330c09c84030b6a05740f78582865b0b2c19683130622368203acac11ac62c0c4de860713c62cc451d84eb098d00f603a803c865b2b042c28abb032208241968e27115a278c6eb88531a9a157c6918ea505961bac71e8e651e0610c41b183c107263adc5d88c531a1a0c5c3f3839f100a0c9c2628d191a5e35146598adb119b3b5c29a862d027236b45eb48ad84120b2c6cb88ad076e10fa456c2cb115a0c4c1888da0915b08241bf898490f73084655420984120ea41db887b125e22b44668209110a32044a483a9158221ec4f183af051e278449181a3114a2c0c2fe88fd0bae110c51d49e1910a252449785730fd624a2466cc31157522b656089e305960a3c5f2843d00a200ac27684c690f708241d483b7075e0b2c147837f1b2e16dc21e819f00de1e741b7808712aa214453c87cf00ad2146165837f06de067c037879d010e221428d88e711d223ac640887b12aa0b9c5608573157621443b98785119a17442eb82e1115a27844948af90e6a28e2428cac11502229458188fd0886214251cc4ef0581278656085d1185122b65608931115a36ba466cac1119a278456088cd14b21652428c7cf00ad08261658573051e) (ReplayFast.packedGroup 6 0x9de13b8abb10a635342188c53062e348c6eb855f15821ee414f8d0d073e0c9c68c8d2f1a8a32cc56d87e70ff613140c885850dd638f47328ea51e06256c75b8e27119909de6188ab884c72f6447685ae84b72b042eb89c10bf9081e62183171b4a0ea45608c210ca6176c1dc8daa8407125434c41ed96f635a20d0c88514aa23ac61b416d891e0e6c259416394a219aa088c9691a7d03b617385470342368203fc07f15890316338863c80ff0b2c0888923122201fc1d483b7158203145f2843d13c6014401584ed1b12365c55b40c5956e01fc1d48ac113c601fc1d48ac1075e044448f89111232248c16580c50726263c3e78a8d0a3a1ee414c84391ad21534471832b157503160888923123e01fc1d783a9158234fc4888ab9190230c455d82030a3a03146cb8d57118d031603f8111124624441d48ac10a3a365c2db82e708620b2c5f68ab9075e24645a484ef115a214404387af15020b0438f80c4818f2f0432040c58ba2056203fcab702220b2c5a489231232244448f8431040e252c2048535018a01fc6d08be516ce0dfc55980ed0f7220bc06340ed81e22b02063c50518e622b203fc2cb17ca2d9c1bf80c70726014c03a82a304f20a8403f8075059609e415082a30f7205940b183d101da118c221827682c71ee412b85050886015c13b8a3b0a8e07b203fcac1081a03b4282844300ae021c06680d302da058c12f8437142a042c03f421791d60c8a0f6c8b10531031608882cb086214d40628ac115722f94559891900ea03b4078ccad19d903b616582a30dd22aec23a8c44818b10c408889231222247c1658da3040e14d409c8be51232085c622807508120f4455c8c8104c60dfc23d8b4906de0e341c881ed053a10c4204840f188a031455c853500ea08dc38f8505032211ac5dc8443159e096c0768da1115a01bc04380f10d5d0a7614e840f188a031423b429d9b420b9c22d88b109de28ec3dc8d9c83db0b2c08884310a6a2f944918911123e368c10381391232085c622807508120f4455c8c8104c60dfc1b78391071a103c062847b16922a445458c3102c213bc16c843108123114062807515721d8438f8a810a0a06442358bb9010e110c12d88ad03da36842fb82a305390b660ac85d10a0a06442358bb908862b3c1168aa900de2a7c6d087af05460b6223bcc450a0a06442358bb908862b3c12d822d01db0a8c13c82a100ae021c2a580ed03d90b6663082c084c711ec3dc816508f2229459f8d68842f2ae409c8b4915222a2c55d877b0a96167c54085050886237c59584b711d61c942eb863f0d0a098a088c11115720e4c165821707520edc5608d9f06ce2f9421e89e3132a0b6455b42178596085c18883131b410b662768ab9158233841c187b9098d0b5e53c8aaa842f04441538ab8840f2794204411182222ada101cac1114a05842fe88fd0bae110c08cc43918de0b82088c119076e05a408c83b719e2389c3758e3d07522b042c28ea51d6e3c0c73282cb1bae278c76b820317ca10f4028802b112e13b46618329064e002c6188abb1a46157c42988051a9a1314088815d0969080e08c8ed7075e0ea456089e30f720a646eb83b5076e33c471382cb17c61bac71e85851d4a3adc7818e65086230241538363130a0e7c4aa839107060c9c00582030abe214c6a680af0daa30c46868d231a3220140958d2f098a1c0c54f8d45087232cc275833b15b6206c316815517ae114c61080871b4a11dc66189cf0b6d075e52f81d682d30b2c6cb843e82bb0ca4193800b100a131473285db1a1a34646978d4519662b6c3168bd7184230246d241119a462aec19483270ec634346048c9c815f064456087b91bae389c2c28ea5015e348c0958111168e05a2095c1910dd638f423d8a5f11fa12340ae40af910e1ee44f1877b1872152c213809d025602bc047420398622aea08cc119156d07be55d8a1b162d0466165811906220c4c6d04119823204b61bf82cb06c9046655b82cb025a1ab421882090232368c23a81ef06220c4c6d041f599f202720f7c2cb054e0d8c2828c4508ba25542218abb03262c5c3bd854b14420b5c0fa88df0ad615bc39487ab08720b041038158825b2adc21882cb025a2f9429a412d95821ee475286eb1c7a10c416582091bae04647818e6518120a9c1b18505073e25542218327001607bc56087b90ef6152c61c82d9025907be55d8d230abe3114429880508f2353475b8e27098a0a7c2c28d0d1a3234bc6a28cb315b6233208cc119062a0b2c03a8475188a11741b18abb033e255453f854b00ae0a8c6d04161958222943cc8c2709b9046655b831503de0b2c1bf836481db04640b080ec83df0c543758e3d1d4a2b04604839f064e002c7818e65059610c46eb82170b420c542828ab70a961dec16584310a6a2b043dc8443110e366418a807506c6255402b82a3015622b44c281e3070607bc50d874309d20e54101881c842f1ee455d8d23129614d42af8c45100a353409c84791d6e13146618e270b0a0a7c6d288cd1a361aac61641ef962e085c0f745a1862a10c41658f030b422b0461c81ee8b432aec6918c4508f224f475b8e27156e0a9c6eb855f1a1a1f9c4028c53062e0e7c1938d191a5e351440a8ac10b0a1bac71e8ea51cca214c6a68cb315b623320ebcac113c62ec20e6c92f13c6095c575403d83e6)) (q (ReplayFast.packedGroup 6 0x13f41604a3189da02ca4f3ccd3157d27865618535160210224dcc19308f61172302c5cd16d5110e221860487bb0f7472c8e5b0dd638a434849b794a210ca4cac9ef05f509fe13f8abe931f064c2218794931729e4526497585ea1da24a5ca5514b22b4201ec03d157d24f656c853486632b14656895a807b11e40c88abf00f60cc419a8067012200f249acab7147a07d2243cac1090e2b0414185b891b71f8c5d948cd92aa0da2464c28f06610c867298ae906411e0e04388da8b8f2ae427d856f0b8d0a3655f828d0c25030e06180bc84ff09fc1984197832e1e0a0cac22303291d563aa8b5f0ea1230653c854300ad22e63088ba2916b123c46448b380e21f5a20cc9e7083122ae4f28400915311ec62248938c2a1002448c19908f2019a43dc7ad15f121464fc8bee905f27dc60347f3957607cc163858300c207aa3c6c9f717a11d764a2854c8ea701ec55b4743963a147a258c94509611cae11b8a97037516f621b85bc8e53252423f472593c61e6a383c23117390b26281885882bb0b240ae451d8a3a0b82379c90915751b5655e88f70b651b4e3b887810d61110635884408d8f17c45014109846207cc01e81090b0516e6560810d0b711ad63f58be086672afc58c83328d5f34543558d3114611ab64fb8d348d1f22943e789b68d1b25544a48368878730241cf8cdd1962345c1e18bdb04311a1e5618139082e0eaa335c61106b5194e1bd8b668c931a743c64641830606dc3d1462f92760dec6b4462d958604e421584118822100a314c42b0805171654d826a8b431094314459f9a462b720a6c06f0299164e15f87e31329158655c8c5515260f4a0edc72d03b513be383870a89bb375c34640c7899a18440638bc11791031e30884cd018d125655f889311810e0e1c18ab689071f2c455430d801a0c34039879c88b7021c2c980cc87df1f3c62043eb8f9e254c42c418b957a088c0c58aa687471fd459042a598862adc55c8c55152633ca151c1911576064c0cc8b56843330241cf8cdd19620efc2b08cb71a1a10941d182190c910a8656c878a852313ac55a4279944226e20ebc1d7158109de2b9845a846b278c6c44075859601d456241ff8fd633fa0fac1f1007905ae2098235090505360868af2815f041c2c14075815e20cc5f280af00ea064c1d4847508b901d603a8ab682570fac1f78a1480ff064455d4075815e10c41ff80af07521ab40958ab904ee0a440fa807f00ea053449289130ec610c4104816b0726014c1528251019a021c17f891b12422f9423a82790ec629fc3be805711be125c10b882f116a22cc0ff4279957631120ffc5d51a7901d6057843107fe04ac55c8d93015e11d41c9805303ea0ea403f8075029605145f28b6704f22aec150891b07522ae40a5888517ca2d9c23a8abb14fe07fc0558cad0d8e021c3e78056854329fc3ab8251019a11740438885195a0a8c4a288d884f32ae412c80cf0322033405180a9092a1ad20ffcabb123611d455c839300a6000413c82a316420a8446c85f3010e03345738251014602a421b86f5021607fc0dc412b815e10c426e80af08ea0ea403f81f50ae604ac22e44dd97ca0ffa0fac0af086207d41ff4477805610f21c8c391091e1caa0fac07f015e11dc55c81f4892b073c0df447797ca0a9a0fac47507522f9423b845d188a00040fa812a88ef0ea40a58be501e1118e21e8d9e88b71dec3ae43d182b20582103c949040d0ee656087b704f502be0578ac487372adc1188d1c8657064469043238a2a20da057c0af156d0a7e0c98c7681db2b042e8896b0b2902be0768ab9015e177c0e6829e85b327bc5e041cd8026005c0e6429d86fe0a7214fc37f053b10f45b3427786fe2f945b34169995a2ea2096ca7518b503b60578d9715821ee407683af076e16dc21e816918622142076c0ed015e09dc0578311025909de0b480131b41081e54084b6839b0edc6d040af815e2ada0d1c70f0169057654382be8257066444840af958a04ac1d780af1582278c49787b904ae05743e78a450346357c0a5899509da131a0d1cac113c624bc3dc8257157630e4160894517a505760578885125e01fc55c857312921fac494412b958a10c46d180af110a24bc56089e30f7201fc0768ab900a60e4c3e78d930a6a2f945b38a8d0a0a110c0958abb0322033c12c8c450782028c05480cd19ea155c0e78aa9117104ae442892f1582278c3dc81a3187207345e986a70a921e3448b875316fe22e43178d8881db22144978ac113c61ee403f8075086215cc4a48929129614d44488be50782256c3ca87df0aae110c45c80ed0ba215a2057cac51582278c3dc8277076e02bc1c982a70e9e2f9421e899509da131a057c277076e33c47138eb7075e2b042c286eb1c7a39944f187b91bae3a946298317073e0c9c0058ed7053a2aec69188530abe353440284c5015e10f478189cf198636940ae8d1b0d5616546598a5f10f502be13b829d1576214c6a68d2318a62ae41da83b717c633c475b8ac10f72278c1d782990b0a39942188363130a25541c88381070604ac629831715723c0c057412b8daa3c0c6eb855f062e0e7c1938d0d1a3234bc6a28cb315b6002c40284c503223b5c7138eb7075e1bac71e8ac10f723a94095862d153e2f5c1038cc3027208c45f48402853b30c455c4277886209dc1538be50a69) (ReplayFast.packedGroup 6 0x342e55c84fb0efe168a133c96904d6099c5644cc78bee342a625ccc710b12fc63f58d588a7f2aec349877b0a7d259e4b38d68963b0b042e78c26927b24f45614aad8bea1e32344ccaf18961db4344463d86fe2d9a29dcd2d157d0e165568aae851b2afc1c2828c805b00b415f42bd9582005415e44239582067c65682bd8502108a15bc53b1b490ac615e82b9056e0ac43378bc1000d181653c8bf08bcb2c743ce44558fde0b2c22a45bb8bca18f222ac44f08aa27dc27c88ba895b16ec3f1448593821812119c48504660de42564d31864e30241cf4d2f876e313a396c72d12bd2ac63f782cb1561316e56089e304b52d464158b5116e1315e07a80e513c613a431c478f846e1d8c3c747d994f61442386c393060e0dba0fbc70d03ee2aea2d0ced715862b1478187d9075216824f9c42718ad04b64f98785152204b24fac77f152229d44fa4411885210424fac9f518b534b61c2827e8093036c02480d6806b01ec06d80350179085610a8abc832b094c0ca4d1d86fe0aec60d4d05827e149a67fccd50e76337a67cc6af196533de3c58d2099eb221444f8abf08f2117a4c2c38313091b8e12c82530dc533b628182f10955130604384c085932ae467682c90199317662e84d698271f34609497592ea0c825eac7cf13ee2f52576c7cf15d920661bd8364902f205c40c876d1bed2b7e56f8ab8905f17bc0f7432b9a8a0cac697480994f234b437c470b8f9e20ba2b2c9f710110efe60483be89df21ac43484ef0aca1c2a679c2d105a632b2676c053072603324dfcac10f6a26fc3cb4ceb8fc60d8a66fccdd19612d0e65981991a991e5e3cb8ac08dc72d0c66f46dd8dba1b8c32f4ae395c62af2616c9f918590e8e2ba857707462e72673c0710f39334e53d8b9b0cda10ca667c241049e2b3a5d7cbaf1581156655e877f0ab132e655f88850aad1efe4a287c911b11ea63df87a91825275e6978d4493ab27544eb8ad0992b173c25a4bb78bd22eda59fcdeb0dca32e2350cab90f0e1a820b1c61102c516762fa8aba86ab2ae445283550b39281627b8b3e92bb10e464a82e08fef2ae44a4877f1562281428087f70fea151c41486ef058109c6442895d157d09be3e3827104de0d420e0cc4f020607024aec89f12b930ce4fc8431135e1f1c47b8c32998f0554431420795721dec2a58206930f152c4a484968df30b844c385430df1288655d877b0a96288265fc5eb198d298e3bd8a62996f046c46145e78bce34ea5a7c42d169d2d8e160856916c52d3e24784b284ff2afc03d847904fd1e5e3cb8b4f0f35190e2ed8642995716dc5624c9d914a26c22d1c5a3157132464fc840693a327441704c7f94f61f5213ec27d19d531de53d87d498e70494090812714f20462637c88d0409022e245808a97132e2456141178efe133433341018202045a634c9f913c131864f18790843b08745b94c598ec629ca620c5e118d130de55c877f0ae62812444ca7b11122b12616c6150a69309e4c18c748bf7176c31c422b8456086a2d9cabd0c2216ca2f2cb590c6d12c63fa84b080ab041c00b8cad08ea0152162c5fb148e1792019c141058a00ca37ac6f503661b6a4a6cab90ae625342d64c2195860b0c6004c0b94f62cba520c37b1481301e274823498032b0c20a8d6697e703942b48b0697df13d433884328723093c216839097db254c3e78a0f11b2113c2a38a9b105d26564e98d328cff220433f899497d3064c0d2890c97b7140c0278af097b32b1453d8a790faa069455d48e58a8623b44724bc98322160a394c54b14f21ca25d8cac5091e2b140d287d4842b066410a4ba5872e28521f8c3f114292e7616087c918252dee56183b705862082254c2510ef212a23e1c9e513f2101a3aec4390f8622143ae4b7992e6113a5b1cb2910f5224603d889096af0b4c0204b4b958a0c1c5a3cac50d4614325a2cd79026f0b4c09b4b3f90da115259cc3b708792cc64978d8896570c1c45444e5956e088c05b431d89ca13cc18e4a1d95362872593c2f105de0332592c4ff0a9d2c661658afa960f18644624639918e18e2581c7790ab12c0653d8a790aa22aea57dc3070ca51bbe28089f7090108166768ac4836f08140db86ee95f318441af8cfb180128962af8a25157529f622784548c5f0b0427d890286fb0df467383270652330c5838ce889272aec53e849288830dfc31741ed88822afa0bbc1ed157d05d60bb81748b4335cc56242198b420862363c0e70d8d0a7615d829c826304c455f4af3911634121e1c39312aa1f3c25543bb87760f0a2c9c0ab0b252ba603a8ac281e303c45624add999e2b1242fc11f10bd20a66b78ab88bff20a42ff4ad7958a0c1c3ca48cd928a2332559c3a9158513be15884ee861b067c186448392d2120a43dc96910f52aae3498bf28e571d8c39541cd839a2b0a122c245157507fe44281fe811f023c55c497d911625f226ac4d5158917662ec8ac085c70b0c171452f8a5e2afa551cc7f157d2a1e6b88abe87570eac5614a8195ae2b0a004c9f50011293661b8abe8a232b14288879491672d2c55d47558eaa2af2187c30f116515f655d8b450de9116e128845a8343068455f43ad875a15f2229c4531571273e5928abc859b0b344e7418f831e33da167c2cf150d29164458afa947303d4522439987060e62190c3211ca10dde161837689fb))) (q (q (ReplayFast.packedGroup 6 0x2aea68cc47d09220792636cd6f1b1231b40bf8cc310f63462527c64f149d31b66548d18855b0ab46364cd1859636d201fc3f515ee312c4aa803e973338a469248c9995e2e623cbc79708f6232264cc08707dd0be66b082f89153377c45444239582108c1024b7f828e04f431d4aa1995236f254bcca9199123c64788b7e94db283c66849b3828e04f431b48a9996e36823a9c3af11511c7e56183a914d9020e4b588be80532ae404180d90a3d009e0138029019d1c761d489b315811a06338868087ef2aec691855f07ed0a8e38f8ac515821c740118753156e0dec6d482a3185d1c760a881410296185438f8ac1158a1c7455e41f588ea07d238ecabf110a24bc1d487eb13ee2a844a287cf199a326455d8a970cda0d7c2f5871d1b7d2a5e4a28abf110a10e424884a48e3f2b1456083a902a22af40a581410c2a1c7c55b8ac51582054455e8b490752008c30a8a968e3f2afc3f589f7110a25143e78ccd19322aec6e0866d06be17ac38f8dbe9b8310e424884a49b7f12945e5823f17bd25be55f896f14f6129264ccc9914f2272235fc6bf0d821f7a624c6ab0d5e242468642f99a4a0be4624441b8abe106a54bcabd17fe066c1bd8abb03261de43ad8a971b5136f66958dbb8abe202a630cd0d1b312e8e4fb8bf08de7221413a42a58e7635346618c610de60a92148c9e31746294414882e09b732fbc08c4c87957a15cc64347e580f61f926dbcd691a1a1aba6dacac3086227820e6cac30596073261dcddf187536ce2398c4480a7140c0294db183c2078c0664daf827205f2630cab715722a4c6218c551a9a1cec66182a5070e2424691475998c22b0205dc0bb0eb1184e3098abe9b5b184464c466b8ec619aa6d5c38306cd03f6007888301f9262e4a9898a8cf7378433d4da78532159a6d2c2c306fe0d925cac417172930d6227882695bf2b0c1d48c3493272ae4280899315bd360e1618d82826b2a4c0c48d95196635045a18d4d1a5604d4661887a9b471cec6948ca69b433494624876d1be52c3655c83931619311e3bf86110e4d084611b8763042130d656187e314dd2c264d78995186912862508cb1188e2c241df4d9f92aa0d9a6cec2c31585366e1618ac283031a4c0c047a7928a272a299c9c1114a10e429987a6948301ec5204d999992202c5eb8d978abe2c6a309c37b0c252b1e19a8a3d158d36566588a99062d32266538a9909ad2c562a08b14941b278c50647a7957e297c3d3405380a6197a33bc8eb0cee32222fdc9e30bf536360948b308e371c6c5284d89973a1aaa6bcc95300ad1e461e087909adb0efc65345fb89d217ea6a1c76709dd20963dc892f104934be44e8aec97e325145f84d1b83ee183258dcd21194d1c163828ac28db72aec3bc86da8e0b107c6b6468393821a0c382486593ee1f3c43241a986ea06a21f0c3e516360f8268ccabb1a46157c6958d408b8b17141604317862e32c46238b091a51345e6b78cfe99f31cec6544cf58fce33e2676c843173a1fec6b48d78997b210c5ce87fb0d5635e20c4cd6f031131267078c489733383c65e45f99c1e17e240bcb99102d32de5cc8df895b72b6c40b4c3b95b637e21decd4307792f5e6a18bd686fb0df468c4c0986fa346a005c37d00150c9e1938d18973b0c9c68d4843864e002a251c8430945135e42184d690f7210c68b44a1981212821cfcc09073d0c5e18b84a08f5327944fc840882eb33040ba42b993c621ea159c7a905810abe15982af057212e43f58822963b320c58e472d8e5a2b0a579ccf51589296e6148b9c943b03ec50e462f98762af21ddc09d0c5d08661dd82188d8f03ec36347178fd62bca368c6d1157903fe0a280fe8c7b1c5c561448592d61212208c41115850aee15d863c827704ec69747bf91321efa3c9ca5b0f251d76093875c97e7039c5f9485f823a217a426c9f919d90af600882bc8a8b1514353884c8bcf25ac2f3497d831a32da02ac00f00a9120e3f484828223221c08846978d2e25f2620c08715d9264e2d68c408adb15b45b1487b8bb622943dc8a5f1325190e3088a510c851fc63f8889910f52a863f58aa09b0b10d413a4c8f875e323c56045fb8ec617ea6b3ccdd0e7632c267cc7fb19f134161138d049a6334c46a78d671a360cfc659818b1ad135e6659833e99f333e419f4d738d5a2b026b8cabb1a46157c4024d6f862e0e7a4ebcabb1a46157c4eb4d699576348437689d6979b152c53c8bcc9acf002c68d87fa9ac70e541b34d5b957e0c1c1464d579902046230dc48f1771167e30d859e8da3186c368459f8efe1bba212c4250b3d0b2655c82590591352e55b8389016d351e4fb8b70861b004c18649ed89722b444f68862979f2f3c3de4d4583e62f220f8c19103e10ac63b882b09a7f0dfc16183669397312c4e5482b93ee20ac1af82e095eb01ec23c8af48e870d044aa874295eb067457a4aef87662bba2cfcd8d0b3d0b6e21b80a305b510fe161843e829b00540068cad0299097e124825f14a512ce21784b29a7b27dc6a54ae581260f7a365c10f00fa1b2c572476b8ed6001a69dcccf04353396410840911ea27e4504455d957202746724115910e157207fc0ff022a0edc3cf4d3594a218443b1835b05c213ac24c863b021e27941ef4163824204743bc85f502c534ce3ac8b490eb51c5e20b81390e2d34b6562819908c1) (ReplayFast.packedGroup 6 0xb0c16987ef089e06a421e82e9007e2f8449c87cf15760b5c227894112a21d8c53c821717c2207c4fd8b6909d62b2417087c1138a158c4cd8406807f399400e8ea700a21bac5778e27158205144198deb15860b0c3728dd71a422aec3768c551ade201418b8b9d1ad220544188515106e2d7456283a90fde1f3c55c8a9314f23b5c3e18eb71432140c62181350f2e17644fe8b870a5230ac755884916ca1a2c72283a71c62142c59f865b1bbe3b3c3718047007d101e3b789fe83532b0c1618ac11066113c4aa8ac5075210ac3f788cd07320e045f0882308321f0c1478407143230f42178503035127ae028801d15822b0c56283a905a60b444f5888d01e127ae00e8051158205144198ac305862aec3e78ac507521fbc53c890b13d52e565f08a070f86312a595c7cf157629e434986170c321cd42138dbd13d7230422789cb139227ac6484aef95860074560845494931d2434b88c693f7113c10b881f181a13a44fd4455958a23ec6174051957e2b0c562805108aa2eca0a2cac30292353462a8d6f0272330c18b8b9d1ad232cc6768b2b00ea23740a28e270a2a1bac55c8a931dae399400e8ea715822b1460a8dd70bb238f441d89fd16ba2e1c2948eab16ca39147188b3f1bbe319c62187968a533a9c5778a490cb6142c1d3852916f33adc4244145958605140a58a1307fa0b441984b2b958605140a58abf06f6284c182836912aa1152581ceab15dd115655d86930ef2115246ecdeb0dca20c2423c9c9087225545b78d7b11b90f5672c83d48a27144c42349df93be211a577c9df1d81210e7258e5e907b392441e480590862012005c00b10091f9e3f388048ff7210c3fd4a7d80161fea539c7e70ff51a2e781868a8e273c0c389450b9e06142a42ec011001a02ac3d8885d00551c761d7871c94c3304c160442388462b12321c7630c8507060c681c082d305a4562467791ce19da185c013142509b6185826c94832c0c55e4a1d9b922afa3f2ccd1158517ee5ca8ac0856b1f9455f40e581ca17ea157c2b5055d283607b80fb184d26f607c8a1c8d8f03dc363499f9a662af2483caef15811a0e2eb868287c30f84560418183022af207fc19d01fd128e3cb84a2846710741194485890a2b0209dc19d02751d76090875c90f715dc5f942f985f214f23cbc4a110f51e161118a4086130c24530464992a60fba023cab901b6011c3a145a78baa08845e54531957629e429841d583c2075423045219572148457385958a060f0a00ec01d158506260c48cb08883109c22044538a2a20ea112cab90a96114a068c38306fe301a028c955128a340200ec0d1003a0ea4562401d83ae2b143248abf06f603442ca8ab914fa08941da830719e21a3400e82cd0b6e220c18180870bb900762ca8ab9157e0dec506864905960c1c4cf80d10d1a33c411283af14fa1d8c2ed83b10fe2278c5f9835317f200740a58051005613b4539401d957216dc00e82e70f0a2a44483401d8bb61d8c1da8abf075e2ae42db888305ce01c418188c70f2e021c00e89bb137a169c2294a0d957e29f45ff46498b2a25e455c40d18b2a2ae40688cd10f9e27dc32488a0933f15cc1b248a192a612aa068c59515721d8c2ed8c5701a2297c522807512a622c43e78a0d0b8a2284324899f0955034653e8abf137e2b1455f837b0bb6278c53e8b2b060e2ebc14787e48147028c0684595958a278c5bc87b90bb6297c69383af07521652693c9e316f21ee4693864914fa075c6ae83ad1ae20c4c188859313ee13b41e1874f098d35c60eb8191040935760eb8a7d075a3572693cb79182a075a616c9451b3d2de655f8649158a0dec1838dc5119a153a5a1c7ef0fd60d9253ec6ad1575293e55d8a791b7a2de222acabb14f236f44b9845493ff2aec34989fe811f140c04747578ae61dec3ab49b3928a1fac53e479990da26cc43047978f2e1e62047cab90ae6023a4dfcac5060e36ca215c40d0856101a4a7c41513ca14ca1a8c7c510ce0d4235ac00b1ae103f61db80fc8bb3375c6f586e51a4d14ce49786b487632a2c1d8451d95821ee452f8c170a66176428e46838bda1a0a499c1d7157d14f66f58d610a7921d66f08df3129d206e69c81f71a6d1e4e092812710e91b5e55f84391b8d19261128ac48a7b1b9469245338a6a305c1ff83af137d089611281910d5a2aea298cdbd08b60c62296c4fb01610ec64998792865714f4296864882ab2e741958b42827b055409e881a844b2b0c27c8ab7149e372c3dc8a5f0f9e099c1128ab7149e372c3e785031b86075c1d88c0b13ee19645e842258ec6278c2ed81d718ae0ea45fc822503ae2ffa112cdcd0a6229144458dc70dae2ae4299843908ea0eb41218d5d044a118431f8c2d17bd37362ed876318ae075c45882b918de2a1a6e5c6ad157537264978cb888cb12342324d2f942a1d0a655ca790a9234ba527c5011572372455f8ab7061e32ac3b189e30bb6293a655c7cf156e140c6e18cab0fb227dc32c8bd09b931ab455d475f8ebe1dbc37d80069b8f14c444587a29b8b0b2c3294dc385a6225a6cdcd9b06c93706460844e9b7f01d45614d958dea0b82664ccc91b751a263448e3099bb33746ca4105820a1f8c38f483f8bb620fa6decabb14f21f82665c193033527fe4ff857c8c77277431d42218442332a6d0c9f90862218a550cd231542)) (q (ReplayFast.packedGroup 6 0x153c3f783ce830f34846958abb1016061c6cc429f873e33fa14bcc090d55097e55c8c551526128a0a2c885028906ae561840f0c51051653c81448353221409841959ace36220c4c8990e5106061c68bac82af2a0c0ab8636828f23a426c41458f9e25144724113910a1e9a045c50b074d011e276881c807f1a441ea401d958a0074560803f008e2b0c0a3894907521fac03a8113140a1f3c2b981ff15222a2c5ff8763110a32044b7808b07521fac0898bff129201d45028885190225bc3e7857303fe2a4454581390e3e27dc34382d306c20fac59e888910d621a422c8d79044206040ca8144811706242a8882114f60fbc24889e511d6239c4fb808b13da0fac11087350e2a06562bf876a83031dcc15681451475044e03a83a912922aec349877b02261fac60a892f0f9e14fc6de8b94828f2b140a38ac3003a2b043e7803f128a011c3f58475075231142a88c9906ba27dc1644147807e2b0c00e8ac10752051c09c81890e3d051e561803f128a011c00e8ac1075222140c080750ec62aec3e78a7911ca0a5c34981470fc21df43b7819515761a4c53c87e10ede1df44428a8b0e6a05d42e0419583fe0bfc39981750b81062616882d306c203c20a3c7eb125e1f3c4a289b3089e2e54503814709e6208c30a8bcb0f56285a0c0c01d182a2b020bac08b13ba1ac20a2cc930e322b4209ac7cf131504162b3878280ef0c5c54c8188808f00745608abf158a00fc0238ac317fe0ea455d853f199629e40898a2110662e9c32e89b2808f2afc562830706f600745608473007e2b0c5ff83a9157629e43e788cd00ee2084082889d1132231c562801d15862ae455f83071b8a0dec46687cf00ee2b0401f876308e62ffc55d83a914f220841b781350fd62afc1bd891f0b82011c1a3807b09a504d60828921053e30ba082cab9157e0dec1b78dc50fd61704023834700f6134a023cab9071e104c2068abf06f62e9412f804680ef00745618abf15822ffc55d803f05a20b4c5a5890880a3159c2e04047957e238c5078743008e014455f80770692134a028c50310c2113c17a82c706860ce201fc051158600fc03a8978807f2b0c01f801d15822afc5ff405180a22ba40288ac315720e4c55f82cb0a2d01460288ac48117085c2ea808b1795014600e8ac1007e2b0c0a28175020a255461683ad00a104160a2801d15863b5c01f8ab915823054082813518aa330c18b8d6f1b120ea44df8abf0dd639947538e3d1bd61b946eb8b9d0ff620544188e270a2a20dc5ae882102ea3adc5f283ff111a348c3e78259152621340148c431b221e5c6368d2b0bb227f45c3852918563aac4248b650d1639141d38e310a162cfc32d8ddf1d9e36ec7638aaf1a9a0f245ec8a0e82eb2b041d484751889051600e8ac1007e2b0c16982d1028a0c4c0ed4145803a2b0456183a905a60b44078410595860ea455c8139020a08e44fb863d0856021418981ab0a4210bc2d48a14826b00745608ac3075200fc09a8ac305a60b4401f801d15820ea4078831303b504d609a895506c60c4c1888ab9094a076c0268db0826b2b0c00e8ac107522084209840d007e26fc55f8ab914f21f3c02b8087094a12342478a1513ee1482028c31106262ae421e8593009a029c067403f998200740288abb158a05145618bb3158230541d48821121605d401f8955185a0d8c189831106322a7201fc01d158200fc55d8051158a30546df8ab9028a2b0c5d983a91042105c48581750fd2399475386eb1c7a389c6f586e51bae34843768c551ade20146618317173a35a440a88310a2a20dc5ae876313ca1f3c76b8bd311822a6c46385cf1886056409a85230bb227f45c38eb713be0cf20bac9e50f9e29940ba8955185a303c3a786b305ae258a0bac7cf118229e45df8609111a24ec1b241459c7a00fc55d8ac515860b4455c814519862d140c04145803a2b0c76b80510dd62b046df81451c4e2b1460a8e651d4e37ac3728dd71a422aec3768c551ade201418b8b9d1ad220544188515106e2d7416982d11572310c6c8813519f217644fe8b870a523aac5b28e451c622cfc6ef8c67032a35320a2c01d15821154561403f803a2b040a2803f07fe06a44aa817483532aec028803f003a2b040a28ac50e3e30544198ab907fe27e456183a9115606a43f48a491cca3a9c3758e3d1766389c6f586e51bae34843768c551ade20146618317173a35a440a88310a2a20dc5ae87631d6e1f3c76b84ab11822dfc2918c43108a04d434585d905f90c6655c80870a922b9c54d80a705d2164a17ec3a713fa2cdc28541a9957629e43e782fd03522554607874f05ae2f820d4c7630f9e2aec53c8b2b0b4e06a217ec76315761a4c2ea87e104421cd45e541a99b82218a01fc03f003a2b045618ac507520b4c1688051111a03c201fc9eb12aa2b0c00e8ac1158a0ea401f81750c7900fe02887cf15760b5c71e89eb1282254456182c30fde2ae453c8693198606a43a487350d2e36f452788c7007e1eac5f0881f089624e431082e10872211c3e080e10ebe158a0d4c01d158227ac4a0895112aa2b0c56283a915de1d8c16982d10fde014455c8abb14f21a4c0d485d50fc21bf418c853117961cdc3b780f111a2152428182550d0a324c21e8b0705fa0ba416086071a0d06a66618051003a05143e78abb05ae38f44f58ac51586) (ReplayFast.packedGroup 6 0xcca056cdd7015906065628ac307220b2c0d284ef075216a4236831b03022b3a18dc469158502b61948cdf052e32cc4548cbd102e34a434485851d6e2aec56281a51a4614a43f5870b0ed2219c4fe8679078a0e1c05640d5851e0e72056c8450d160f6418d40a1958a028441a408b811621243f08734815320dc56140a195762b145618151029e10f44fb87d901521fbc1fe87e312ca1f3c558885f157222cc42080850fae1bcc05080ad06d2165406a40a9958a2b0c0a8814f087a012c3ec8abf157606940548ac5158605440a7843d00962aec0d287cf0fb22afc4fb8d050fd625e40eb885f12de1e3c55c40a986ca25e42a781d71572140c597884107de02a404380d48fb32b0c55d8ac50fb20b4455889b315711f665628ac317662aec5ff8ac102a206944bc8ab9061216dc3ec88d88b8729ec508446f829e054450983090fc51196561840908ca10a4505846f159d0fe61fc84650b85194e1828652937b2ae42b987f693670c3c56c89aa9337062c690499980fa28c2330c5db157e278c49787b9018a04c21f4cac3044e00e45dd83e912920b94330850311e217721f4c3e90b6d23c62a38b6284ef27d4308877f17de1d8c34985a7179a152c29885e304ee1bec38087c713de2a2c4788ad09327039419545e38c221a4c3bc883b0bc51d663da87589317330c6d145e38bea178a4c3c8851901260e4a28c628cc719c4331496f957e22144978ab30ed5257e6918abb10aa36ea379c6f3157d23664fb87cf128a1dec0d285290f1a17c459487a711b230a42a38ab904462a9a4a3c50b0b0a1c6a413c75d028a20ac12884888e6f3adc3568ea70e6d06a60d48abe8937278c24d844f0cff13ac41345098a1219fa31ec8570c7922de42b88f890132afc44287f1092a297c2ed89e3149a251c4c180c508711b2627586711332031235ecd290e8518365b183e30d51178e5048808841f2aec2a1853f1726083a2b6c66d0bb6048c08f88a50bd618342b889e3116e1af436485e30ad922ce54a88b2928f048c08f89e3128e2b140d28528928f2afc24a892f0f720ae412b88b086572ca41958b62818b13ac06246f3925e1bca154ca5f125e1ee415448e581ca2d8a459c66b0f1f09340d289ab0f1e18541ad4893947629ec3ec8d848ed71dac13a4775928a1fac49781450f9e27dc6668a068c1f183c3c38949110a29e451d818913062fba267c775099d207e56d881e90eb261c298486193ee182c5f648559a2e3354661873b1a5228da423c6eb1a11210e42188531585210e4218cc11571210e561801d029229da41ec4eb0a31207e19188a9103d20ee4e08bb6863739141d38d65063520de1d48b888117144c04547358d161cd41d3402d805a164a419c73b0e850c0650d83010581207e4fe8736902b30ac38d47e18b0a3a9a3edc37d14f91f0e6048a7c8e671ccc6044743952e36ec58d8bd68d2f0154163452193fa1484375874287bb1a5c2908e4507b900264a380088f83348c55d855f10091e5e55c895313251df62cf80b08ef725145ea475f9bd6328c3af46378c6e2ae2344c51511521cec55043d98cf61a221e3c3c707b211723b5cce308690f566f583d48b1b3adc51945878b1a161a305c60b16760d7a2c3c58708f919f621c867d0ced1d7e37288c88eaf1b9434b47499cca2d8465d47439c52328239bcb870c622114345831b074d022e38d872901151cd62858a3305a9194676586508a732a5c20c4425943614e218dcc2b0e36142a0c3cd0d030e0c9210cc219084a378418d430b801a0c2a399cd171ade3372389ced10e250b5676882d48ca33b4432847299d9e1c4a38dcecf05a91c6675587da8e2b378465b468b9dae1a2a388cd8f1079145628a883c8dff363c41b46e79b1e20ea2fcc5f910751b8e3cb86e68d6732a43734697995e38ca0c3c697030d14c634985308d630dfc6cd417f8d2e05fa239c4731585169e53c85a689df13bc56246ab8eae2af2350cc8918b901ae0358ab681cb03d407240fd802e03f234bc07719f11a161e688dc8cbf33d446e465d910a303a32dc9f913c118f642a865e8a7314e4160463b89f2216a31cc47b0fa918de27d86a08c532d445db82e08c4319bc339871a80ef01dc14f460990be281a0d6c1af035a2b7a0bfcc6102fe0c922eacabb14f21bd44fc8431141228bc4528c328a7317bc29c45a78d261bf42f68a6288c7118c561457f965212da29fcabb0a861bfc459453194f217d43bc86f88a5327dc3e78c3f0bd60ebc3ec878c88d310a4206840884532b3c2da822886f311a4246845e84530de4114846e88cb11a4232452199b2210a0fbc1f70e21145e4fc8c3e894f278c26384a70f5a18e222dc2cb08b513ce4aa8393139513be1d48c4489a72aec1608a1b0bde15f2192cd0d1986128468a83251a1a1cec6cc44ab8a821382251c19303222c5a239c2cb06260c4449e446391e6257a22dc14f02a2118a22cc4cd0c762b4222ac45b105510be1d789ac880f3354203442b945a3652180c3010a550fae44383ea883335046cb83bc881f254c4c9440799861cec6b643eb8f9226f21eac8751c610f3e4fb85f509750f264fb8a70875b14043058bc2868f1f3c4d68a6d0be22ca20c3c1870e7633221a1c58513bd0cf627784c8867330a43d343198bea27dc280878709750bf64498b5085931f3c4fb84f910be))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c0cb40a58096028441d8ac08117012c05086fd158601c409f88430aca022c5e640a180962b0c038813f044e12a405080a5158a1c7c1d481ad1aea2a543f7819b157e1a4c4fb85f514f21f3c54e857d149e14fc42f86fb0e02132437c8c9b1282254446b89c51926181c13a40a59086012c18c8ab88143012c3568ac08117064c3a086a880e3210c66a8cc306521cec66f8c0900960c6462a8d290d662ae44fb85f5158a1f0c6f586ed158638f453c87cf00e21a4c3bc86111b5a282437c8769024a1e4c38e852301162b040508843009601c40458ac113ee18443bc8a091b5a29e434985f50df204945618ac50f9e1c740a8814f041a10f410240a1843e02646a08dd7079a2374601886717e21bfc73280a11c4e17644fe873681430dec1838b43171e218a045c9f70bc501c6562883500e22afc372884300961bb418c8c551572028466a8cc306521cec66f8c091a521acc6a78cb31c4e14f471e86eb13fa34c440b8515158a37ac30a80a51bae28fc6508e451aca18c404587cf14f227dc4a287eb0eba05140898863105618a44e389cd01a9022e7328b651d6e022a052c04b10862b0c30a8151029e209c21f40718f9e012c53c884306322ae44fb8ac515860dec1838b8f16862c94431820f02a2053c038886b10d227dc30a8151029e06bc5db89cd06be02941ad41af9956180c3e78a7913ee1e9c22788991652150c58e896b191e1a52038c8db1342079400a82e700e206bc1fe8aab19062d1c2f2826d107e2b02107c2c914f227dc2fa89ab041e22ec41d8ac1033230ba0f2c7cf009629e44218319157227dc5628ac306f60c1c5c789a10fde0b44169886313661a8c0f28b7d149d022e65d808a845319c4219421f99ee21520f2c7cf0096210c2fa86151a8e2b0c0a7815106322ae44fb837b08de0c144668b430a7e22ec4318bb7138e27341af80d586b621a4052c78908ad02866a7880b1336215204ccac305862e22025cac3158a2aec0258a9501322584050813f0596104456080d5157e0f8c55c8a45043e02941d78b3905ca1712052cac30132029455d80a1158a012c09f82cb0822258406a8843034a2a5455c81e517c6089c10d824f048216042da8c1e843f2b0c04c80a515760284562804b027e0b2c208896101aa210c0d28a95157207945f182270436093c120836507022b3c246846b08bd079655f8a451582297c1f187f10ae6221449782a90c1a15a447b851d09ce27e465f827481ab0b2c0d28227027e086c1278241060e2a341c680ad04510296050804b158a02644b08ac107c62b0c55d8a95014a075c55f40a592c22b0455c83e919e1026655d8ac500962b0c54a89791571012e55d8ac5034a0284561861100960b2c1c88099157e035433581d707522a9418d81e50726093432e874f043e0c4c1888ad9043612f41158a0b0d9228545f182750262202423d828f0f661eac69a8c8119fa0d0405280870a0610f41a2887b1495087e561804b0596026455f81e507261d3c56280a11576075c32e824d07520c6c0d28aa5108619ac1c887630c222d9c605818112ca0a9c1c0821f01ba2a8c13a8cd707f21b2424c815119fa0d044f285cf010e02142818c23068a21ec4b841e59586012c0508abb01322afc0eb8ac507520b2c18d81a5154a19ac1c88ab9066e0c54189831108e62b644fc858103ca104c4a48be30611079642186110efe2fbc21c81d7034a224c23e8a3b125e24e449b8a7b14ce29d45ec8be3022e11b466781e4866f026455f80a11576075c421866b0c222ae43bf8bef08722b140d28c0b022a26343be4309941634ea06ac099157e2b0c02582cb108602843088abb158a069419b885107522e2406a888502a2053c14e843d1572302c18443378132075c55f43098efe2fbc3058d5681332b0c02582cb108602843088ac515760dec5ff83070e1a33c45608a8d15720f8c2ed89550efe2fbc4fa85730cd60ec44f1899305c20d541a987530eb1012e0508abb158a06945618309157e075c1d48c6f15762b0c0508ac506122afc0eb884312f2012c3f784590cd627dc3e7885f05a22ae41d4809906260a8204cc965073209d2025cac301422b141848abf1576075c4218979157209340d283a9154a19ac3b18611081e11644aa804b0cba0d9c189831106ea2b6449e821b08020cdc04c847b1762282a22ccabf03ae25e455c824d15860ea40d28c6f157e19ac2a784f908721f3c4fb87630c221dac68c88e3127224dc2688a6714ea11643fe89ec881f25145d1811d12dd0c264fb87630c222aec0d2837b17fe0c1c56085db1796103c1698ab10f9e2e3c2a78ab90c8e0c242e18bd0881f176c30887630932039433583e3060e27dc5d98a8d0fd6255445d89930aea2d8a1fcc6110efe36e21bccab90efe103a19bcaa3157e2b0c26588ab0d9209d436b874f12aa356454d87fd1929035656180a902a2053c21f40a1958a028441a40ad86f22b12050cabb15862b140d2892d014205440a7843d030224cc71e8ac3029e0544421861515762b140d280a1059624b46a78cd51a0a330c39d865319e22ffc55c8c5315823a940eb895f0bb6278c71480c5188602b456089e30bb62b0c0a8814f087a0b2c546838d03ae194c55c8cf112920dec1c881a507f211941d785b70ada0d4c0388ce709ca021c2d884e11242146c2b3833701aa) (q (ReplayFast.packedGroup 6 0x2aea003cac303520ea40638193035a2214038804b157a0074308892f000e2ae43bf8949059600a40d2866b17de224a014c04b157a001c55c8071018e06b40d48bff0752221427781c50326302c0258abd129218446438a91151624bc5af80010f5611fc08a86bf0842021c473802900fa1e7423141c58ae22fe20d6c1a917fe2afa0d4c007157225240258abd1582031c34d869d0ae600745b1861d1a16171c27d81a7022727dc2f081ac818f012c0038abd15721dfc2b98b9680e3001c0258abd003a26f2014cbcb099a2414310400780962af4308804b157a00740148007018e06a456081c5082e0ea455f888505960e4c0c289e116ce050c2148375188a21c4123811300e107163e787eb128a27dc4318abd15e213e400483a9030a259437985eb19f60dac12a89af157a299c4c784b90eca267a0d4c04b157a184402580c7157e2214497895900521b1455f8885125e2564367899e830b0d840d241758a2208c403d84790389050e12e8b4e818f2c644a287eb00962af43bd82c913ee1f3c0638bff15820f8c19589a9114a17ac5ef871d1669031e2ba8bff15820f8c5b1400780962af400e861100521d8c4cf818503be002455f866b0726001c5a48a8b1232050c3d5862f0ae22afc497804b157a1a6c34e85690ec6184433584e7118a13a40d486f30872140c52b86c1019e12d41d280c701c2200c3d04007957e22144978abd0c221d8c4cf869b0cd61d5417f8b210f56001a0a1cabf110a24bc003c9e7035205d424c867104521aec0a1800683bf00a458c818580962af43088763133e064c33581df00962af43088763030a267a0efcabf110a19842078ac0830b1a7434d8bff11ca2b02014ce3d03c22b040ef802900962af43bf825100e30ea40b682cb07262c3411c81a513c2010c5b38c4508520dd4038846710e2118c50a822f04fa0b1c0fc818483bf077c55f888500962af400e87810ee21d8c5ad820d151605d43758e270ef21dfc62a8d6f1a9a345c65e8cd5052e32cc4af8817064607847538ac1005209441658b0d00862bdc75b8206841b3adc0ef8abf110a012c55e801d0f021dc43b18b5b05fe05d43758e270ef21dfc62a8d6f1a9a345c65e8cd5052e32cc4af8817064607847538ac1005209441658b0d00862bdc103c2a50e2a081c1ec8dd70f9e13045938c00840f39140a889fd03cb0be43b68d2482a30f140a841e183be2afc442892f00962af400e87810ee22d6c1f187f10762068424a82a90f72297c5908b630ad232e40f684e711d219dc21c89ef13b217ac33281290c85077e58c8028838b2ea408181c5027506b63f58945089e21920b6c42d02d9035666a898a8053310c0258abd003a1dc44fb87cf15e219543f58945099221a443581ad158209443bf850303be2afc01488850f02324c5518aaf09f224bc13a866b19aa1de435a8d4d18aa345c14b8cb30d0a389c71e86eb06463a9c75b886f0c9633a43728deb0ac22a8429e89fd078a211434583a70a161c6c6158d651c8a328451f8dd705c60264019828101a9077e0258abd0ee227dc3e78af10caa1fac4a284c910d221ac0d68ac117fd06be6eb814e835b0ec41568bd0827f1ca4519813e834b2a3c38f41978f7222143f5894503422fdc25c81ed11ce19dc4f889d905f627546ac4167957213d40b385a283031ca409fc651027d053e4548a3f13fa32845c38e45029d026656183a9151e02620afcd651c7a39120a7cb65029d05464228d6502a1055e56183b70b7d00265488008829f18c465d8513029d0546615814f8d161c6c09fc50b074d044e55e85730efe18443b1855917de263c2048c81023227e40938c4681ab2b141d480f0811729e404540a58ef622c452d40a382be140c33a40a192aa0e4c55c854b0ab9022e55c8573040d0216092853080e31f5c04280a280d3326c1708a071272158a029c955128a34fa025c04b0bea2b0c53c80530dfa01a409f8ae10d2619142d38ab9152a2b12034c053158a01a45618ac500a6012c41d8ac1075205440a7843d014101a6335883480a701c40348393158a2b0c1658afb157e19740258a791086022c05285550e9e014c06a86930ef2184429f8a091915035656280a51069014e562806901162b0c03883a9014a160420982cb07fe10b4421855506360e4c57d8abf0cba012c53c85f5034a335c4d58aa50ef2184450a8a0b1412014c5f18875019d02960388ac500d22b0c22d82cb15f62afc0258151029e0a743ba40a19afe2b12045cac300e20b2c57d81d7157d01a6562804b00e201a44b086ad158101a656280711586210c55c8cc107222fa4165804b00d20ea44df831b154a2afc3078be3141602842c0821b0482294a034c0a5158a210c55c8be91586022c1088ac10bb6330403883910096152c3c38a790bea0b2c1bd8cf1060e02b41b7868d04ee06241c684bf0a4e07840ef8a0b15ae01a421483af1422305c5bb82e502ae320c37c40a583ae2afa050c843009633045618ac5075226fc55f860f17d21e1c03882cb0c2a05440a78bef087a06041b1892d12aa14c43e386e881172b04025884315721e1c5628ac300e218540a8814f0ba62fbc21e808b15721e1c53c837b19e21a340c48a890c6e15fa045c1d7157d01c65618071027e029420b83ab01162ae402580a10dfa17d41138a79093a2b8453786930c8a) (ReplayFast.packedGroup 6 0xec12087410e8a0d443cb40b7906a122430a8ad90dde01bc0e388ad0772021c170859b0b3223842d58427025e034405b424d8d5a2b02112cab700762ae44298c311575032e55b824d10a62aec0a482150242047c111803b157213dc4a982250b6211440658abe849b2adc126803b15722fbc120cab700762ae4128877f0911077e4528a5105c217ac68d403b956e00ec56141b7925e26120dac1b7157619742a18be6808319c409e84328077094c0ef8241158200ec3dc824f13c601040cc826506ca0e2426384eb09d209545ba87e904e20f041da86ad036a2aea12ac03b04822b044f181df0f720104127826506ca0e2426384e91046095423d8baf01da175c220427195821ee44f18baf01da175c16084270a5e3312132c25303be0904560803b0f7224bc3f5882304aa11ec0bbcac113c62ebc07685d702ed09566c9824d04822b04020819908ba117c1da8a7b13ee06d455d8bb50d3e20b4556425383be093c01d82411582278c5d987850fd62cc20efc0410096088c55f81af08f20dec03d8891066a024421b81de849f010416881b5157609043568ac0836b063c150403b858601041bf836f1b06364c1208ac10332088c126803b04821ab4560403b9576062c0c78a9505420ed413f827112aa1f3c22e879514f60fbc3c68a0f080a021c528882b17221c840da803b1569093630a86111069092e503812117c20b844f287a905f909060208ac303320ea41024239851a360c4fb8b5113050106188831300822b64561421f8ec20a42109cabf0f720d5c4978b3113321ef2034cb2d08721f3c2fa82d70a9a133c31e894112a201a20fcc9450f9e2bb4507845481ab27e429a40419196094c3c58abb04a220d402087ef0bea0c1c55f831513ee1f3c56182d705960b0c3088b5114d2182445d836b105624e449b895108761332020c78b157629e44658253106a130c2fa804105d227dc06a82651a79010646582530f162aec189804101aa1f8c56140d594f2232c1288835060e2afc189831506221ab44fb8ac3158202a43088b5114d20f3c06a885714762efc55c82a11575035621c89c9181a25545b785430e9e1822020c43d05ca012c68688cb04a633543ed837d0f16348455d8251106a0c1c7138abf062a06643f78041158608e423a871f01520ffc1d48c771986375c4fc861101aa0c1c55f8313062a0c441118ac3127a0a846c98ad913f22aec41a82130c22198c5968bc281ab0ca45968c5519fe07e406a821f0d5e0f3455d86eb1c7a3adc56985f50986282437a8c510a4626d45cd8cdb1d4e245c732881e84731e2c55d86ad158108be474843911a2234c2ff863a84570ebc3cd40cb8496317a060c397091e12ca036c06d0182032c56742298dca349200ec01d156d089e18b8cd50e761af210dc3270d5e1cec66f4211957e0a0c3094207957e24bc103420f90362894503420d9a1a1cec20c420795821ee44b341f99a1a35bc1938d170d5e3354661873b1a5214e20f0c8050ff61bb4686832683bf0dec05b414d88ea05320d7cabf06f60ad2049c285012617ea00ec04b003a2af20d6ca41157504fe1d48204813325f421e408588ea13ba038cc2b027d002e00589791571002e71e86e51bd6001c732804b157a007466a8d4d00e21bb4349877901321bac0d68ac11d4e0214690890b00163adc53c8c31035e25cc62a8dd703be1ccc2628d69106232cc60186ff16ba211434583a70a161c6c6158b8713fa17647138bb3060e33cc2864085835a01c40258abd14f227dc3e780850cd62654142408580e202646188c55035a2b04375804b157a00743bc8a93000e39946a681af03c2047404241e19d4e38f45608bff1c4e1b946f58cd51a2e1f0c6eb84c510620c8c5ae873313ee29e43e785f51d6e1de40ef88450d160e9c285871b18562e1c4fe85d91966078427c84ba83c32c24621828519861b8a0efc9f70bea1de429184f9097506be3e78a790752014c16184151b0623046728315173506b63568070813301c40038abf17660c1c16882d301320ea407841a989d6316204cc6ad158101c6003807103523adc0d680991c7a1bac3728deb00962af400e897918aa35bc6a68d17197a20c40038abb17fe389c1918cd5052e32cc2ec89fd1cca2e1c3188dd70e7606bc71e86e51bd631546b7804b1a9a2af400e8d17197a20c4713832319aa0a5c659858503be053a0d7cea718562de434583a70a160b545198b651c8a328451f8aa1188615820d6ce3d00e21bac3728deb00962af400e897918aa35bc6a68d17197a20c40038abb03522ffc713832319aa0a5c6598e6512be14f44fe8b870c6206b418a85a0835b38f403886eb0dca37ac0258abd003a25e462a8d6f1a9a345c65e8831000e2aec0d48bff1c4e0c8c66a82971966257c29e89fd1cca2e1c318866b0f9e27dc75b81e11c4e1bac71e86e51bd6001c7328a5f0b0a06b40d741e19d4e30ac5bc868b074e142c16a8a3316ca39146508a3f1bae34fc0298b010786283c6bb41df9886158455040998132360a0e2ccc3065233fc39d8cd51a9a0efc55041ad9546012c55e86110cd6308402989f91ab21ffc40086c904e906a60eb8070818f3a945608deb0a7a27f45c38a3f194239145b28b0306861a2c4a383a680e3001c55f8abb061e236c1db8bb31202256a014c58d05a9001e003804b1212))) (q (q (ReplayFast.packedGroup 6 0x2ae42b9884d0e7214d460b88690f7608aa07ecab7003a2b14585812d156e076456280fd0272094c3e78945157e221409481d9156e2afc3dc8885025a2b1409c82530f9e25141d78a4d11da081c09c8ab7112e1fac497884d1aa6100a103c0991abe2ae412887eb125e28146a988a508721ec410e8b6a82531fac3f28acd11562a0442c8b31040e140c094829d1162225c4ed41bb957e1ee4442810d021e1f3c4a28139175e279460b88ab0f6210c41d787d11382293421c87eb189504b655b801d0272076412987cf128a08c423d81bb0e0e026403e8abf05ca225c1668137110a1ee452a8a590a062ae42b9812d0fd624bc4268739140a16bc29a8c1710d21eec25c8439075e1e6c3b985cd169a151c57542538e3e2b120eccac1082e20840ec4251958a11e403a8abe813300741188ac5037e2e2c2db8098837f2b140378313115a06fc0e7845e83db2b040f683a9158907b60498ac483cf2b0420b810d15ca288a0eccac107522b120d6c439179e0b8203bcab918aa2a4c03b419988f611e445e81d91499041604882b480e72afc23c8073061a0414199417194d22f144c14089832606640c881ac802f343438a86ad07ed004655b8011002a2b142db8251157a27844fc8b49000205c420f82bd11ea094c12a819102ea2afc44289450f9e24bc00b828f011214141e08a7b09220fbc0f685a517a223a40b785eb0be20b845d582c0802f0bac00b8011002a079a12acac5057a1ab455d4253958a0c44562853b158a0a7415e41ed94f62b144768977181905c61288abd15222a2c12a8abf05062b1400880150b6e094455e89e113f236d41408011002a2b142db8251157a27846da8255157e24bc4fc8a9115161ee4132819104fa05c453d87d508f637244f1861106be010421c41718022005456285b704a22af45458a9113c227e412a8db504ca064413e8611157a2b14003827905422a2c5488abf0f7222144978b490e7e1cc413b81ed0bd605c44b189e3008107b61328abf110a00041548abf0f72068444289f90bea1b74504827304a622944bd89d918662e140f642a984ee17ac2f886b705821ae45d5826108720b843e38c1085432afc44289f9133e1ee449789e306be18cc0208235122a2e6a140cac1050a17ec23a8611160202241028c4503262aec3bc85f505010a0e4a287eb053a004400a8ac50b6e005c21e850514f62b0423a820509de064c55d82830c890a760088015158a16dc00b843d0fd622144f089f90f9e141453d8bd10bd61e9a141c7cf06790a065048a2d0dea274213ecac50ee20c4455f87b9034222141e08dc903da19dc4ec89bb10d60bea13ccabf110a23b42e0427793f22f4433387c714a1099655f892f13f2000455d84c314f21de42fa88f70baa2b4c6038a1a84ab004400a8ac50b6e005c44a8ba9090e2c4c3568aba84a72b4c6c68a1a84a300ec562424f93c613b4598424d995617b42f98338848716dc5664079957e01e41a4833484830514415423d81da0b0211dc9f7157214043bf894d188d08963d282b4807313b401c8b30840711d456e83c709e1079e6ce8b8c838f2ae42a5855d143609e207dcabb01f620ba097c8e7128611f202cc12f173d00ee5618ab700960664111803b157e0c1c23c837b1a2601ec4488451035e016456341479582278c12d412f92961c0a065cac1114a096c10185fc816f2ae455d854b0b8e07ba030c0750429017633684328077032c55b803b15720894280805d00c20c4418a831315b2254c41a89f716021f3c51d82211665018602e83a90332081202ecac100ba018401d8ab9016e08942808241079103ae1d789f7187d02de065803b157202dc2a082e108720d4205bc0cb087200ec55c89530a02090455b80b7110a2ac432487b912f20d445d988fd130a0b1417040b780762ae428089530482166c0658439092223f426c82e10b62291c22887a280c31ab455d405d80c200ec55c89531582089428080cb04822adc0cc830706220c541898ad9106a02dc11e83151582032c01d8ab900ba29ec5e189f70f9e354202ecac100762ae455b819901960894189831115b202dc0e3831306222b6418a803b1572254c112850104822adc0258199044600143db8bdd028e23a4043849101d604bc1898a3d03e6079c0e185f700ba1f8c06a84ba838f20d418a8307048208ec31c81c6847b2aec2a5896d17ba09e43a58c7708f608f46b582e0847b2aec2f4850f048619a20e3cab912a614040e38d6b05c108ee5588ab8838f2ae44a98ac10a0203542f0823d105222ac3d7823a825f1c0c23d8d2c81d72fac23d87d4816f0c544a983af13ee1f3c61f8b1508720d44170406180762ae44a98ac1044a14041208ab7049a02dc1838311062a0c4c56c88350e821d142cc854700c20ebc59c82e50dde1712030c03b15720894280824112a62adc02588350e8a166404385ad0b461d0455d80cb0332088c097843905c2124400287b71a5a11ec2ab870317d6352c51e80eb03e60b1c0f38061038502de56080b70e821d14112803b13ee0de44748350816f02dc4c7803b1572254c56082250a02032c1208ab7106a18543e780570a8227dc1e48cc510ce1c9a097c9f70bc102de1268abb00762ae44a98ac1044a14040658241156e012c0cc8223075e0ed44fb87cf187e10e405b80cb075e08944fb8c3f0872) (ReplayFast.packedGroup 6 0x1ee404b40b396221f3446980b303220ebc1188445089a06fc0968b8b0b5e0b943658a028167135455f8ab70f72064411880f5017a135404b85ae814b064401a8ab900721504047877f0ae603d40b38c3f16e60b842f887b5183a0acc53d8d5511aa0b942ab843d11f9025e03e8557073623f41098a8f182d01b60478035157200ec3bf857301ea00e405e89e118d218443a889111232151c2a0890d02ce06444ad8abf0f7201b465f88b10a2d01b65cd843914f631ac2ab40118752081430881930ea2004423140358072021c05e8ab7158a001c1188035017a02ec23d816f01aa025c308806c812f2adc562800704622aec0c88097156e2f6c5424097887a2ce40e08460806b2afc1bd830715ea2a3403d830d006a2aec04b82bf0d5a121a04bc141005e030c542406d958a035401c854b0a92023c3bc8ab7000e0d5c04b831106ba05bc05987b9017611ec04380bd00da17d428185890d3e2ce432d406d807a034c066843d167232b406f82e9020611840528583082201b206ac16f016602ec55b8ac501ea00e404380bd011e22b406a83af076a0edc2db815d150a140c4fb8611025227dc2818a59158a23f453d8c3f128a25dc34787cf0b82216c43c80f710b104a66a48aba81ef1b4c11740d5956e2b1401c8087115a02ec23d83c1188a110c4dc8abb01ee2b1455b819d02de02f40008cad02ba2a1428180d5096103de07b854911ed03de0478abb0ef22b140b780b30f7200ec05e8129157603dc0738143016504a659087511222248c008812913c222ac38282e513f205941808ca482df02ec0598ab708f62b1401d8039010e02f430a8141151e22b447985b70002004462289b91576187c5138575028722c421240b3817611ec55b8ac5000e00ec05e8ac1082e05341d488f50bf60a3c0a18141151e23cc2118c451372004455d892f0ef2187c4cf89250c4e02ca0a1cac5158202f438f40bb958a02f40a18ac10e3e050c55b8ac5000e2b041d485fb051e11d40f380bd082e23d4086814d046200ec07a803902822a3c4798add188a0004008848703262aec3ef8b1f144e1de40b781b909a602ec1004143958a02f40a18011156e00e40438183115a23cc38f81751222248c3dc8179025216dc4ad817683072adc05e80f5158a050c48889230f7208c41ab8a8f060e1f7c4cc8d8b08022ce40bccbdb150905d655b80f5028624443dc8a9f0735050e0a1892f0f7203d401c87f102ea1fc40a180f5156e2b1400387b9163e00ec01c8b19149a19043ef88d511a605bc47b86d507360db429b826106e21de451385f50ea22d8c458892518ea179c4d88981115d05d63bd894513ee1f3c38b87eb199a2d8c43188f70bce219c17084390306233a0a1c0f5156e2b1400387b9163e24bc1188039017a064c0b98a2902ea00e40b9892f0d4a15e40a14175957605d458c82cf149a357c46a88d318d22f442f88569028505d60b981930ef6029457889f70f9e22c4105848509f22f4456a8d550c81050e55b87b9158a03d401c8111014a2c8458c892911a2293207ac1430326227c56280f5110a2afc2868d7281eb227c55b80f5000e2aec442803482872adc07a803902f22b14003803b113e221444c803511ee2aec3bc8d8681eb03d455c877f123e2484562803b0c6a1b4459440f5956e2b1400380f50d4a2aec0968885157d03d65948ab7007205e40c98ab9123a227c07a82e5077613b40a18ac506f611e443b8b8a8287221455f412d825a2b12059c633103900e6562803901661ab456040b3817a02cc55b8007029a23cc008800107522a3c01c8779040a0214282819314f623fc6be86da816702f405986ad007102ce38f8ac0807300e461b403d82822a1201cc03912f22adc55d8191007a29ec57980bd16320e4c167814302ea2afc6af8357151e06142088ac118fe1ee423d8471163e2b2a01ccab9156e2aec05e80391abe05040178bdb005500e601e8a7b15762cd40c887eb157e2adc53d8af304622c043ea8505158211ec1ab87b913c62c7c01c80b282eb2adc1678d5f0a0900f601e889f15d900f661b803d157504b60c8823112b611e42c581bf0b6d03fe16c8c46807b2adc0038035110a2bb201ac231157e00f41bd8034817b2adc169836105a20d6405e8c37158a23ec07f8ab7017a30dc1b0812d05d21a942f787e3031e29e436d412d811e02f46558a790f7e34f207fcabb1abe05d455f88cd0f9e222402b40bd810e0b0c1b082d30fde2adc56288ad11f616dc4ad8b8b15ba2afc23d8ac1125e1ee40bb4097883a264201ecabf06f600f2047cab7003a08c409c8ac5017a2b04086841708ea0ea40be81e7128a023c04b843d01fe1a5a04bcac5017a2b044a2808f07521a1c078408f812e2aec55b82d3026e023c44b412991f6004465640bd812e1ab455d409991f61f8c03787cf0bc9025e04b81911589025e00e8ab70462025c3f782c305a60d8416880bd158a080c04c847b08f22afc3dc892f02ed03f66f58dd706520c9c3fd84c510620c8c25086af196617644fe81511c8a328451f874312f2306205ecab7003a08c456081ed021a105c0ed8daf00de1c2204bc0fd025200741198ab706f601ec3168231158a0c1c689847909b6026430d802f017a025c5464129821a043c3e781d9128a04e455b8abf0f7206ec23d8a590132225c16681370a06)) (q (ReplayFast.packedGroup 6 0xd46618329124a248401b819300322aec6908097013615cc2bb87450106286c55c8c55188636446a68d0d158a30bc54983170d42097c19383a908ea2afc71383251b6e33d41de820508c2205c71e835d14f61bac1918027007214f43df89fd010e1b645738d390fba03646128af707aa39140af8631014a137401f85131d6e1f4c7538070804f00dc04d80190326025c55d8c2f158a2afc1d4847508c229ec2bb8a1b0e7a1cbc01340a58752229a013c02702e1026e55e803b1589025e5608019157600dc4908925158a00ec55e85771436025c1bd83070fa6089204bcac500762af400c8abb0aee00dc50d8ac1111e2afa013c6df0dc21efa00cc0190ae62af401d8ac480332ae456280370316020c00c8e3d15821d146a6803519860ca462a8317173a2a4c62186e319661fec1e68325102e157c686873d0e5e15dc0bd8193124a009c58c8abf1c4e1bac03a832319aa1cec152871503ca04441608a1b0416348c1b582190ce2025a013c0371572062c3a28d4d006a330c1948c55062e2e745498c430dc632cc04183251bd635843fd83cd102e2b1400c8e3d004e1b946eb8a3f11921c442bb817b0e462b0448984a709d613b47528193012e2afc714837b060e01ec2908ca101720f1472289751aca168204bc6e51242246c37589fd012e256c26a83af0922316c21c40979d4a2b047138ca11c8a325c75b8150811b2afc4748624804f2ae4562803703160064560857702f6064c49089251226246c3e788b100c2009c159820b011a00dc00c8ac11236244c4908193158a1f3c03080270242049c21c8350811b2afc6aa8b7680c3283c6aa8263157d009e00c8ac11572062c01a803702f615dc4588ac505861cf4391872f0326249441585df1abe01844ad882113722afc4f281110a4a0f4200ccac5006e2ae40c5873d0e461cbc4908925123600d41d48019004e001401c882b0f9e2c045074027804e12946ad84910f9e27dc4768863189626a4409881109bd009e48d8921006e064c55c818b01062b141d48d0d0e8a35346218925006a256c04284a5157e389c1ae8311062629ec04b4019806e2ae40418ac508ea07c4490891b086e00640138084803311d40f88ab90752064c163801912b6129455f88ef0921020e0038ac4804f0d5c1ae8027016900de01b8ac480ff0634057403780762af42bb8575006e22c403f4037806e2c04560407f924a00ec55e85750aee029401d8abd006e2afc18381af051e0e8c30b85d10b9235545aa807e808f11e41838a7b166a29fc55d4037808e020c55f80371576023455e85750aee2b141838d5b035e2b0414788b107461744506408d80762b1201bc08d01062afc02389250aea15dc5628007060e0a3403d81af08f206445608037051e0a1c0f988b10d321b1c530408d957a00ec5624083958a011c0598ac1082a020c1618921124e246c01d80a918020ea455e88f5054627e42d98ab901762b0423a838b0752105404284a5087a123c083890707c2026c1f8808c81772aec3bc806d178d02ce4928ac500762af42ba8577014a2b1401d8abd0aea15dc45840a582220b042e886c68107011c1618921124a029402382c3160a02cc0a48abd0ae62ae42bb8575008e052c1bf82c312422b144478be505822bb41b78c390106021c1c78abb0bee06446af82450f2a22d441040b39582300456240a5814a2b0456282150ae615d42bb807511622ae42ef888f15da0b0446387cf00c2021c2f387a7115a090a052c0a91589011e0238ac481332b047538af71d6e0542036c6710cda2efa028c0db15f9011e492891300da2afc18381af051e208c436837b08f201ec19a803b157a15dc2ba89210f9e011c458832d0c2e172c028404780762af455f8307035e0a3c2b98ab9124a244c56083a9042230bc43f816911f60a8c5ed802b097a011a036c6e500762af462180071a1a353449089251226246c01a8cc30dd63adc3e780a5075202641b0830700da00ec55e8c430ae6001c6868d4d1242249448d803506ba0c1c18883131c4e025a036c06d1c7a17045078e2713ee2aec03a874d1896093429180b31d4e03f204cc03512362494490803b157a001c3e780a507523adc37586e51bae330c2b98d91188631541948d0d064e2ae454986e304be08346a6832518761fec26288171226021443f8abb1a4202640a284d700da01d44108deb14ca253c51f820f0a4617b446485f9184a13743ab884701663a9c0a88e3d1c8902ce2bb8575116222fc19640a58aee15d456087b913c62674458832d04b6174425785fc812f1f3c50789f7014a2bb404385c10e9a23a471e87cf1d6e1bac3728ab91986047c1108523016601d43a3809701f902ce59986110a0607e2052cccd1735025e0ed8ea4811f13741ee406d957636b43bc85f50dea092a030c925060e10f455f82e904d62c8201fcabf1c4e1bac01f40399632018455f403580222af401d8ac480232b1401a8ab9011e00442b987f680232adc003803b006a2ae43bf8573017a00e4560814d002200e456080bd034900e60478035157200e42a0806d02e61fc447b8501022501b63088035157200e42a3806d006a2ae43bf803b0ae61d444918a9115162464488875b156e0edc1d7800701ea00e42a0890d06aa064405289f916a602cc55b8191046203d401c80bd14f6355446a8abf0b5e) (ReplayFast.packedGroup 6 0x20743f1838306c906164c6811e8307004c1838479033a2e2a0bfc04b003a0712005cac300162ada07ac0f50e5105ee07a868a82f324bc6d54175836a2afa034ca0900d105ce0e38aba82e306b455f416f8c22109201cc039156d05b66aa8ac482d3357c55b40fb927e2b0a073c0e701f505960d28ac282c71974562415f82fe03da0aecafb156d0566025862e82af10d4562414980222ada04ac095156d00f6169803c828b09740b6414396322ada09fc1af156d04be0c88c1e825b012c5cb4129876621fa08fc215156d044e0f087c082232234042410581b60b2c01d83a9157a36b4125854311da29e4606410389f2058a07ecea71856375c3728a3f194202bc5198713074e0b5428540f799aa0f4c0c340f58a160e9a06fc19d0879036e18a8ac481ab29e423f4071815e01c2066cea502a1012e0258ab681872b146188135157e0c544ad80a50b6d030609f8ac4817b27dc30887cf15822c546238b830a0218041fc87b710e61ddc4d38a75129609ea04dc329064e275c3578135056d00ce23d8ac500762af400c895b08ea2afc5608885125e07fc0cc808d15162a4410f819680232b140608053017a11ec01d8abd0c2227dc3e7854f09f2026c029854f0a060b0c01d8abd002200cc0ab843e8137030c3f5886312b611d4409880710222afc6e4809b1581030e0298b250a9e13e423d83771b062afc18a847515821ee413389e3175e09c407685d7101a0a22060c0c1158a27dc1d48ac1075e0b0c1bf803b157a29ec22681331b4a0dbc00c802712aa127c11d83c309f20d1a060cac513ee0ea456083af00762af402980eb0f9e153c27c80c1062a0c1c5368abf14ce29d421c835108fa0b8432081a70366018452c82b10ffe24dc4f640c1958a369422f8bf115e6066205ec46108ba014c4fb8ac5060e2afc1898311062a29ec01d8abd0c220b0c38287cf0a9e238c50784f911d223ac21c88e714a217ac4d78bd1138e08fc5608bcb182a1d9c57c40bb873e36244eb829f064e007468640b98a8204ba059c3d90aca0fda057ce3d0dd6327a056c105066902a64aa894506c5029616988188137213c21c409783f6237a04ac313031d024618788da8117347c5884083800e2ada039c2cf0879016e04e8bbd058101460c78cea807f2ae44a484aa805b014455c40278fd6009c5628215003225143e7802d15821fc402d807300ea24bc041819115761534475803e80e7016c5628215006a00b456089e30fd6009c55f81af06f611e403d828f066a02440398ac508f20b4c47d8b8b1aaa31044564073812a09fc16e82df10422dec1d7829900e606440cf8abb0b26022a039cd5500e62bb4436808710ba18ac5c5409580f60dec56089e30fe21f3c4a287eb158a112c0398191157632ac61c854d16c6231c27e856709d20bd42de84de81072b043dc89e30f9e018403c825b1382175c1d7879080f3278c227867f198901ce562895b1aaa0ebc6d385c080b700b45608585003a2b1401a89e31d4a38f43f586e5004e00ec6a68d0d1986243c442889d157e38a40d7828f00b60b0c16588fb0896095c621826d1d6e1cec14c876901f9016e0138ac5110a06bc55f847900f60dec19a8091051e085401a802d15821fc444e88c7123e243c4f187cf128a1fac01d801900f20ebc1da8299151a025402d828f0fe2227446389e31872273c5948da905be095a02dcabb0322136c0568d550106123c00e8191157e01ec23c838b05be0bcc2c781ab015622b403981cf00b5020e411844b052a113c2b3829b05da0d341a54079851e2b144428abf08f2278c4108c4505ba2aec12b8c391651016e34c8158805b009c562803b0752021443f82051576064c47d819f005a243c48f88850d56356c1088613157202ac2c9828f097a2622016cac5004e0ea4102819f11f6021455d887f160211d43e787eb042a00642e08135157200e402d8abf0422184c1bd8a8d13ee00b41458079196a13ca02dcabb0f9e25143f581ff11d6239c5458a9113da1d843b7861103d1009e562803b1a9a007410a8d0d003200d4661889f06c20c1c188831317ca38f455f8e27128a1bac03a80270dca1fac75b87cf00b62b141b08215060e2afc00c81ff0f9e2a443f58be5006a12f4497802700ea251444f80a91582068401f8abb032201840418a7b01362b043dc8b59012e2ebc3cc847b114a11841d785fc8137026c5608215060e2afc03a83af1672096c45185030935026e29a8da110d221ac409844f1782137a041cac5006a006410a889f060e2afc03a802706c207fc5f280a91582068401f8abb032206ac1c587cf15222a2c3f584bd128a0d7457685c1010e239c4f687610916020c30b861911e22ae43a38d5f04b2307c0608cfc80b7026c3e78abf03fe2a4454587eb158a12f4372892f00ea1bac4a28e271c7a00746868cc3046a06842c2882509da00fc62188691576016c07e8ea507fe076c426802a81372b0475383a916021004507840b14ca148c62180fc812f175c3118c3481072e8410b403f8f9e07fc5488a8b0fd625146558a791872153446382c115da239c18e89a50d0627b201bcab9183e2ff2013cac50f921fd401a801d042a0c1c55f80750dd625147138e3d17ca0d8444f803b1a9a343466186e514720ebc29a89f91d6e312c3e9899715823a9c0548b011886238c3a680fc8033)))) (q (q (q (ReplayFast.packedGroup 6 0x26c65985d913fa2e1c6218e3d0dd6375c6868c551ade0c9c53984c510620c8c32b8cc315722a4c192825f029e161400a404d9576348c2af81db025e123c1698eb7097a2b3450080a90f9e096402680a71a5d02a655c8c5312a6156c4508a3511d2140c27b82e10056148c11084ed150a38f43758deb1bae34343f384c510620c8c661809b196617644fe8b870cae0c5c44d880b108a16ec2eb80fc814f1f3c45085910c9101de0f382c6802b3a9c0c54013803a003c3e78e3d0122375c3728ab7004e399401d8d4d023e34340ce8191033e23ec55d8d21002601d43758c311bd62ae462a8d6f11b6044c71384c510620c8c00a80db17ca10f416b84bd026e330c18b809b113632cc2ec89fd170e195c03b81351d4e3adc0c54077956e30c455c8a9318aa00ec6a6801d023e30e47538eb71856212407e8c430649005671e801d033e2adc013819d03222aec00788fb002630c455c88db1c4e1bac372811f00ea37ac0488dd7007635346908c551ade044c2628831064634341938a93160205ac3e78e6506c602a41b28d81072e015c04380a7156e009c00e81911576003c0ce88fb002630c455c87cf01522f4c1b183971b020ea471e819f11b6389c37586e5023e01d46f580911bae00ec6a68d2118aa35bc08984c510620c8c549816b002a39946868001058230e47538b5d0176208420b840d0796330c0fe8ec718860c5c19284d7147e309465084dd015e1a441ed871902aa35840f289fd170e277c03b40bb9d4e34346b783271bd61bac0c88d21075211d471e85b919863adc18b8db7113632cc2ec89fd170e30ac42480fd101634dc0fe81b1081a0f7a053c2bf0b26013409b80a71986147c6218d9104920c94371825f041a0fb475b814e80ef2c0c0c04013956e2afc1838818801f2adc013811f1582278c068800f033a06440cf8abb187204d455f83071341003e0688ac1002a2adc013803b1a9a007408f811b157e099c0078c43196602ec03b8c3917e9003e75b8ab7004e399475286e50122375c00e811f00ea37ac6018e3d0dd600ec6a68d0d15820e7c1938a73098a20c437f8b5d001e161442280df010e04e400680131c4e17644fe8b8718561c6c07a41398dd62b042c28ea51c7a399421e80f10026389c2ec89fd170e02fa06fcac10b0a2adc0138e651d4a1b940488dd7003a047c03a8deb180638f4375803b1a9a34341cf832714e6131441886ff16ba211413387b9001e034400a80df0dd62b042c28ea51c7a399417380131c4e17644fe8b8718561c6c07a40df858222c42e8839d01be10f405483ef08bd04d63e78091002a1ee41338c3105822ae45e98955015205e418889890b25046e55b830b002503c64568ab681bf2adc0138e651bae007408f80751bd6300c71e86eb00763534686839f064e29cc26288310dfe2d74422800d0026389c2ec89fd170e30ac38d80f480272adc1838479014a2e2a007cac10b0a3a9471e8091156e009c732801d023e3434009800f03062afc71380750dd6176462189fd073e01dc5c3832714e61a141918b5d13be3adc615871b01e9034656085851d4a38f40488dd70dca005455b80271cca00ec6a6801d023e343416988fb059637ac06380d10026060c55f8e270dd6310c1cf832714e61314418832316ba01dc65985d913fa2e1c4ef817b0e363adc61540d195821f8c17382c118722aec04a8ab1157101de686839f064e2adc05d86af018601da063c8fb05a61fbc56089e30f9e2adc3d6848312d209ac4ce80db05322afc1bd807b08f205b446683351716159c3c188ac817f20540bd4091956e009c161837f06ca2adc01380911572047c18380db157e04d455d819100ea0522048cab70bbe024200acab7030a2ae417280270fda03c400a80bf060e2afc37580f11c7a389c172843d003a037c59c80db002a3a943728d0d030a31546b7832714e62adc55c8a93004e399401d8d4d039a37ac0088dd7098a20c41918b5d018e046c3568aba818f230c661809b1b22310c659815f018d02fe153803901a20da44aa8b248123360c67080df0291020655b8183112a26845fd88db11f6255464c830280732adc6c18abf027e0dec03d8479030622544d08bfb012202040568335072e0a5405f849306e60a6a00ac0f10b0a1fb4372801d1a1a061462a8d6f064e2ae41728ab7004e399401d8d4d075200e46f58015075203c4172813913ee04a200accc309d2278c18b86af0cbe32cc0a68ab7002a0c4410887b9030d05366568331002238f455f8e271bae1bac1918eb7029e36444194129803a2adc0a68cef15761a1c65682bf198e313a078c2e5156e00745608475075203c41188139050a105c343810d03ce05f465686f681e31b9400e818515722b0401c8deb1a1a31546b7832714e600ec6a68c151bae13144188ea705ca2adc0138e6519860c5c3578cb301e20c1c18980db06222afc7138e3d03b617643e786eb06462aec6908eb713fa0b5c5ae889b170e062a078c03b1a9a0074686818518aa35bc1938cc3062e1abc65986e515722b0401c8deb14e630546eb84c510620ea455b816b0fda0b940138e651b0204a4060808501e2067c47d8abb1a42084446d8ceb1042226c71e8e2712aa0e5c2068a650f9e1bac19188c103fa148c4058eb7029d062e6158b7901fa05ec40583850e35061e55b8d830252) (ReplayFast.packedGroup 6 0x294a020c7b906760a4452884eb00821d9c3b085190f0221f41978881129623ac38140998c221d8c148408f82ca004a044c3e315721dfc044809d09f6020402e8c8481130f8c058408195721dfc0d48c6902cd01e65f7895c80c30184040800f13ee1f3c55b806100a600e455f8011000a00ec55e8ce1157201e44438b15188d02060a481910d5a2aea030c0391c4e2afc00d89c3001e33540088e6500420c84372803b1a9a375c14f87c3098a1ab414b8cb315b6020401d8d4d1bae003c66a8abd00722afc14f87c3098a1ab414b8cb315b6006c01083211c4e004471e832300c23994002826701120044007806100762af46868039157e099c165805b03ae0594153408980ee22a44fe8b870c6201e43e78ab7054e0b3c21e813b0bee1e345808012810337ac00585d9180634343738077147e32844238b870c623adc3a488450e3603d203cc9f71572254c3bf85010b3e0274414879680c31ab455d8039157e001401d8abd00c2343452f81a90cd60b84551811103ad018601c8e271bae00ec6a6800f053e3354356829719661cec66183bf154222a43e184c515b6006c0108321023e270c0088e651c7a27f45c386311d6e21141fb83d90e921c6c07a402b8cd604c2013cdd70076353466a87db098a2b6c7528e271cca01dc08f88a91c7a030a008cab7004e00ec55e8611156e01ac0028089156e01ac002803b157a004462a85010101004655b803b157a001401a823b152600441838e27003600ac03c82c318022b044e18ea50106157c6a68d0d19860ca41938cff0d5e32cc67a873b19aa38f401083210dca34a41138817064601843bc8d231d6e005c11489fd02a239146508c430431018601d8ab7157a00143e78945005601e41618c0115820644308806b110a20ac497806081132aec3bc8240810318443bf8987136d004603c803b157a2adc0c88011000a0aec11d407983222adc035807906c20214018407980762af455b8083032200d4308802b00d62214002807902d60ea4617847507fe03045528b010aa21024189835d091e1034040848f010611d401d8abd0012184455b81a107ae2f240e48bb9039e0bdc67e898701fe0a42040c2a302260ba403f81c9039e218467e4079956e01ac0c8803195821ee44f1892f110a00ec55e8039128a1f3c4fb80bf0fd60abc0d0806114b201e4412886915f100ae4fc808113f22adc0358885000a00ec55e82cb00ea10a4216861105e20bbc11d81f914f629e45808abb158206440158471019e1dfc02a402b956e01ac230845f16720fec01580310fd6093a040c03b157a2adc013861100d6001404087cf1c7a006c01083210072389c0418d0d006a330c19483270076353455b802719fe197c19186af196625146f5806b110a0064372801f157a06440a48dd70bb204dc3f5892f03fe27f403b8863151628fc43588691942391404c81a113c6018457c853281032aec3bc8240808f39140a840399586001e01d8abd156e00e401387eb011200ec55e8ab70072001c0518dd71a9a34340138cd506fa00d439d8cc30652337c6248cb3028637ac6018cf515b61fac3728307018e0b4c5468e3d014e25543e78979099231541138d29147e2324054804707522b0475286ad078a2aec1fb808f0b41011e01c8ab700762af4004847900320c1c4ad80470101031e55b803913ee050c01d8abd0fd611e400c8307112a29ec0998ab70072060c00c803b157a028c24f830705a223ec25687e3066230bc55d82e7075e2b04063816e82672a344aa80090f9e132409983af02d216744d641338102256a044cab90a0227dc11d87c510ce3012040cc450326022455d8d430c8900e61838ab706f60294099836505a20cc41d48081007104ce55c8307156e029444a8a7b001e04cc0c88ab1023504ce4fb803b157a167c55d85f5148634f400087cb085e0cc2051c377001e27dc1618479060e028c0078611156e36b43568a7904722b02051cabb03222ffc622814902da2b041d7815d026608ea017c077046234340eb810d082e1cb401e802f014504fe732875f0dce2d74422817b0e3630ac5c38e3d13f900a67538b0316f200a40bd4139957a2b1409bc77913ee18445618775001e0d7a081c9f7020504d609080c5052208dc554412983722c3c0e140f1887a03c415f411f9152114a053ce3d014d044e21e8adc80b72ae43bf85010b3e254c4c6805a81bf178438586490a82113a037c19100de0c4c3ce81bd039e117a068c9550dd1030e5ae89fd170e004e75b8ac11d4a161400940bf95821fac3dc81768097012c55e877f013a056205dc4390cfa13e4436883c815b0ea40eb4071970e328442280708017002c562405b80b62ae2054c8c90a41029e37f87110dd62e6204dc0351cc902462a98387157501de55d8d23083501ae55f807b08f20c1c1bd80ac80ab261c393404d832207d200ec2371269005611b82230ab1004e42280be801f02443728ab7004e399401d8d4d003a047c3e7800f08ea05ac1d48b01002603040cd84610626036c5f28311157e389c03a804d156e009c009801d001e030418980c315722f941d48475002a04dc1188417021a27dc0948daf087a01540358076802b003c00e801301823adc71e83a90336389c55f86eb0dca047c03a8deb012200ec6a68d0d156e009c18980c301b61f3c16b8e651986)) (q (ReplayFast.packedGroup 6 0x863dc8383023a048409e804080370b2c55b85350036006403182cb0a6a22ac20080070022008416585350036001c218803b157a15bc3bf89f9059618441778abf0c16198c21c816302f204c42c387ab0902012a010c19100a9006e1658535086200ec6a6802118aa01a400d8063006a020c6618d0d044d006e0108ab907262adc0088b0d059614d42168429000a006c686812f01060a9c60d8be30702019a00dc2cb0a6a008455c8393156e0044586842d08521004002804300420b2c29a843100762af471e80071c4e2afc375840119aa31543998d171a9a33d43578cb30036184455c839302c622ac3dc817900c21b2401540439582104c0428551006e013c21e810118f20b1c0ee804280c72adc0088b0d000a07cc097806915720e4c216842905960a9c60d8be307022b3c01b8a1501c608b4123804f04d20b1c21e806500c61e7a034c1910021019e567803701c6013c1638c7b0879018655b8011000a04bc55c8393059614d4216842908020bc40678037086e037423880c915fe019c5d6809f08ed006e20f8dd700350086165853511561004003802100aa0b2c200803b157a1dfc01088ab000e2afc0308611082e1b243358763025a10e434d806b0d361d8c0ab86c114f612d408a806880d71b0c55f86c9087212d431f84e90cde19cc0258427022a09d45338a750c0d006e56d801a80ab2afc71389f9086201ac5608cd51a1a1f6c008812f00762af421684291c7a353455b8055012618443bf835f17de33541be89d70d5e30e46888a790d3e01b468b40939966023c0498cc3083a03cc0518a79053e01da051c43100762af430889f90efe0d7c5f78439022a028c06d82a700b5028e55e86110efe0d7c5f78d0d1a9a28ec621829f01ee01dc62985970d3d024e1948cff157a18443bf835f17de353403b82271872344453c806d0d3d023e375833f102e0c8c0094055957e00ec55e86110efe0d7c5f78439158225240048885130e015451d87b714f6299c230847b19720584498892b134e045a009cea515821bac7328b5d00262e1c4fe88a91bae3474133805a80db27cc629406b80762af43bf8611160231bc5f783ac80d313a40584061800e075c55f40218322004200dc8a9023e27f400d4011957629e4008401f9bae19ec2038c248037026c1658b870c62023c060801280232aec2fa8021003e006c00882cb00762af455b861100c2152c660868109461bc40348abb0bea00ec55e86110d0201ac08a87cd12d223b464e406b957617d401d8abd0c221a04073854b0ef207bc04e84fb14d60e5421c80571ac6303c1c18175023101a656083a908ea31bc0608c7303ee160c083843d05ca07bc4a9847e80c32aec008801b003e00ec55e8ab905960e4c0b186110bea1de4030803b0036004455e861115761de445b406180da0daa02bc8850a35008600f8011059600ec55e8abb0ef20c1c0a18ab90a9631c42e38a7901ce109c06a8172803f001c55f401b80220b2c55d803b157a006c008803b00ea2af200dcabf060e050c55c854b18e2006c32c801f14f2062405b401f860e00ec55e8ab7014a046c44a8a7b0945006e01d8abd156e17745d9401180722afc01d8abd15761de455b800f13ee00440a481930c221f3c55d8a7900a6015c5048a2d134a260c06d8d82802300e455f86eb1c4e38f40078cd5157630c462a87330016343401d8d4d1a2e197c1918d6f043632cc4fb87cf14f22af42fa8deb0ef2375c09c85d90dca1ab473289fd1d4e0f145c3801111f2282427f801b001e00e455f88870fd201a200dca1b145a1bd4215844f08721ecc63282851986089c51f8ca1015e00a2008c03b0c222af2002c0a700763534035800b1a1a003c66a837d00c22b041d4809319860ca467f86af196637ac0518c55044e3584694865f0e76006c00f8af71d4e004401083210dca001475b80a90036007c0308ac115ee3a9c0088e6500420c84372803b1a9a01ac0058d0d001e33541be83a90126330c1948cff0d5e32cc6f580a318aa089c6b0865f0072389c29e86e716ba211455f81911c7a05244fe8b8701f902a655d8d2109c6329c612813e814f00ec6a6806b001634340078cd506fa018456083a90126330c1948cff0d5e32cc6f580a318aa089c6b08d290cbe1cec00d801f15ee3a9c008802106421b9455e810307ee3adc09f40a392f201ae0308ac108ea01aa048c0cf1a1e034a035c06115820ea40f3806a80e72adc03982a680d7028c007803b157a1844035877911f101ae01d800f01462af4035866d166501ae0308ea70022399455b8e3d0036008419080a70286389c01d8d4d001e3354661832919fe1f0c68e8dd7098a0a5c6598adb06462d7415380db00d61cec55e8611000a02a469181431c4e2adc00882a701b634746eb806b1526003c661832919fe1cec01d8abd0c22335473280051a9a02bc0488abd0efe254c03c409198aa34a455083d918860242054c0bf170e27f44548aa11a5231544a980a8817f018401440a98efe01e2053c06b0146003c0308ac1075200ec55e8611000a2ae43bf80a7188a036c02e895300f1029e051800f00762af455c877f079e2aea035c06b156d028e281806115820ea40078ab70596004401c8501109620e455f8ab91a3a0a9c1c98c1b17c605e41c0810510462aec1478145019e04ac06e83e7025e) (ReplayFast.packedGroup 6 0x2416580110322046c55f8e271c7a00ec6a68d0d001a33541be8007151e330c194873b19be1abc65983bf0e861f6c55e808f156d007e0098009059600440c8811b157e001c087800d0c2a001401d8abd156e036c547801f08ea07c41378bcb052219cc337866d05da23b41638b0d0efe01e405c895700b1007e01d8d4d1a1a00240068cd506fa001c5478cc306521cec66f86af19661f6c16580110322046c55f8e271c7a2af455b83bf0e86023a00ccbc3157d005e0088ab707b2375c02984908027002416580071a1a00440c8811b010a054c01d8d4d0012003466a837d156e0a9c6298d170d5e32cc3ed8e27157e38f455e8cc3044e023a006c2cb002200ec55e8075157e064408d4009800e1854008803b157a2adc01a801901060644004837b17fe11e403d814312b605b456083af076e0ed40068017029602ac07881bf010e08dc0878ab91292004c2ee864f02b5005e006810f0022020c0c88ab700120dec003895b00f60c1c23c83b7076a050c55c8949075e2ffc560816d006a006430a803b157a1dfc5f7801309da008c5c580f1037e021c11b83f30bba056c48f85070c9a025c5914013957236a44f18bcb04de22e405a8a510b6200fa006cab70012020c008819112b6050c55c8949075e2ffc560816d08f2001401d8abd0e562f240f980030f9e2b8c48f808a8013004404180070c2a00ec55e8ab7157e01d4442800d08f600243bf894917de261c01682a3003e2afc01d8007157a01d4006847b001200b415186150efe2fbc4c388a516da043c0098017075e1c9200fcbc9003e00742a880bd198900b60088191003e118459c845e803f00ec4c380070c2a2af43bf8bef129222142808cd2803b049c2eb81de802f261c003861500762af43bf8bef12922214008819108c21404669401380222afc003800d054611ec1658ab7075215440b583d700261022004c0830022003423d8eb700763534686803519860ca41938007157a2afc03a8cff0d5e32cc67a873b19aa1bac7138191156e38f40028ab918aa2c3404a8393044e34a40f9881717920c8c02f801d054600942c28a59002e033c00f80351986335462a8d29007635340418d0d044e2adc55c8011157a002455f8e270322001406780d9005a2ae455b80050022033c21b82f501c21cec44280831a1a00ec6a68db107ee0f646eb805301761242016c6ad0fe5007e0f284371c8a27f40f880cc803b10f45c5401b86520c9c67f8cf50d5e32cc56d83230e7633541138d29115202cc4fe80468027001c0128ab70022123c53d888500762af403a81910c2a27e421483fb188a0d7401b89870c160fe2006c00700762af455f8075110a00440418191006a18540028ab7001a2c0423a8551010a0c4c1ae80130f720a8c08982e900fe073c0f988610059004e041801100762af40038615006a2afc03a800d010a0d741ab83130aa22adc23a8b01125e22140c88005143a2c7c50f88e90026007414840138546044c174807f039e07cc430802c801b2afc4978009110a2b043dc89e3034229340468a1f175e239c14885d70ece1d845e085090871001e0078cd50096006c1d483b7075e001c55f86eb0076353455e8ab7015a1844686837d003e00d43588c5b007a0b2c03983631572314c4aa877f17de345c21c86af1966003444387cd0c0a009a006c007157e1bac7138e3d0076353466a801b015a34343ed83b7009600441da8ab7003e00d43588dd7098a0df401e807318a6345c3578cb315b60c8c55c82cb06c625541d483af18b62af4308877f17de10e45c08ac113c61ee402280350c222b0400682e502de00bc0094045857e03c4037808708f6171c11e403d876e004455b803512f227dc55c816900a2165401e401f99aa006c0038abf015a34341be80110322157c1d48ac10b0a3adc75286eb1c4e38f401d8d4d19860ca467f86af1966007c01d8d4d0036001c55f80ad1a1a33541be8cc3065233fc3578cb30fb62af430883a9076a0edc1d78e271c7a004455b814700aa006c1d78007157e0ea40a382cb00762af4308804b0022064455b800505ca01140f9805708f62b0455f87b913c606dc0768427009d015e008800500362adc165804503e60ebc0038abf0752051c01d80ad157a184402581911582117c34c8a7b0f72278c0db826f175e17f415580c5019629644dd8057110a221c153805a80af2afc21c81710b5e25540e881cb06c60ac4224405582d203c455c8c53010e1dfc5f782270872015c047401f8292197c2ec86ad00620c8c4fe8d2300ee399437283c5003e01c2027c557153e287c09a84388097006c1db83130fc6111c2268b3901b600440c88ab707522b041d78007157e001401d8abd001e03ac56486ad009601140f9804f03ae2afa027c6111582042434c805b13c61fcc1a980c51899012e4fb8ac1001625e455c8b570fe607cc17681eb0bee18445b889e30195006e0038abf0dd6389c71e80110076353455e801b1bd6002c00787cf1a1a33540c8837d0292375c4bc8ab918aa345c3578cb30bb227f40218e65110a2bc44a287eb0a061324308803110ce2c04042835d03f1010e55f86eb1c4e38f401d8d4d1a1a003c66a87db098a1b94418832318aa2adc55c8a93170e18c402080af194228fc62180f6808300a42c2851302f61c6c75b8cba80572c045cf860b1919))) (q (q (ReplayFast.packedGroup 6 0xfd40008009001a00ec55e80030cd63a9c0118307157e1bac71380db19aa330c194873b19be004c7328e3d1a9a04c414787b3063e14c46eb8195197a32cc75b8adb06462d74422817b0e3630ac5c389fd02fe22a200bc5870259001601d8abd0002000c3b1801515820ea40118307157e036c0098009001a0b2c0038615156e047409086c90ce2126469a89e513ba27a410487a9051e0f9407d842d188e2ae460d839307060e0414983f10da602442818432800700547538ac100460c1c55f86eb1c4e036c004800d19aa000466183290e76337c60480131cca38f400386150022001401d8d4d157a2adc6868bc90aa233d435781f303a607240e78cb300062c3403b881706462d7400c8c531a520fdc38a81e513fa2e1c01480af002e10e44fb85e080330e4c024401580460c1c55f80db0002004c004800d0596001c30a8011000a00ec55e8ab70042008c1838abf01b600040098009001a001c30a80110076353455e8ab70efe2fbc00d8d0d0abe00642b5801f184a101c6918a790a8a1a9c295811900fa005400e8128803f008c1838e27157e1bac71e803b1a9a000466183290012003466a873b19be302455e80db000e18543bf8bef003634343578cb319ea006400f88170646399401284751d4a2d7407c8ab70e2a07944fe8b87008202bc1ec8dd71a3a016a010cab9161a306c67089e3004200ac23d8a5f1a8900ae55f87b90706001c30a803b157a2adc381808d143e1c3c21c8099052201f400e8237025100960118307157e00ec004800d157a036c00386150efe0094091812512a601e200cc03b0012003455e802301b60c1c00386150efe2afc00c8123024a254c03c401980762af4000802301b60c1c0038615001200343bf8bef003634347138abf19860ca466a873b19be004c16580111a9a2adc452801908ea2c045e4801d0231006601284470032182c02e85d70f5200aa00cccd518121abc6598e3d00320462015c4fb0af5009601d8d4d0002330c1948009001a335439d8cdf18122af401180db060e001c30a877f17de006c68686af196600447138abf002638f455b8bc9003a006408c401b957e2914543801a804700241658011156e008c052830b0b6e11e462240238022021455f8e270012003466a800119860ca439d8cdf0f8600ec6a68c09156e0a9c6298d290d6632cc55e8e3d03ae34343a1808e8037039445882b88003002400680070c2a00ec55e8ab7151e05041538ab90efe00041d785b719e20b9c55f89f70b3e2a6c1f5809d1a05000601d80070c2a0b2c004800d156e2a3c153836312aa31a40088c4508f6008c00080850322046c55f801b0a0a29ec5608ab9000a00944b5826f01de001c5478011010a0024006803b054e314c6a6802e804b00ec0038615059600240068ab7151e0a9c1b1895518d20044622847b00460004042819102362afc00d850514f62ae462980051a9a00944458547092e00b4077802a804b0024006803b157a001c54782a715720b2c6348615004600041b189550022311423d80850322046c55f801b1a1a314c68b8d4d05823444012402f805a00ae62180f6804b01dc016401b95822af455c877f07c6027400d86c30d9a1d6a011c007156e00246788abf00222a3c01d8abd0c2a00341538ab9059631a40a088830f2a23cc17380df0b3e2a6a00dcac101022ae41f187b9148a02c40448baf09f632fc0928cc5101e1fe4481401380120b2c008819102362afc00981d70026002416580110322046c55f800700be043c30a800500762af455b83a916020214637810b021a10f433580250ec62f2c24c86730cde006c08c8a3b154602e44ab8c9280372ae41c98c7c8027002416580110322046c55f86eb1c4e001c02f800d19aa399471e80050076353455b8d0d06fa006c6868009059600440c8811b157e003400386150076353455e8013075e25ac4b4802b0022004c1d7812f0012003466a8d0d0fb60b2c0c8811b1c4e2afc003805f1c7a001401d8d4d157a2adc06d8a8f087a330c0118be30e760ca466f83a11966007c04784750aa205ac0f8897f01f6123c56782f301d201f40d1402b810a0d8c153850512aa2ae46298a7b0efe027468b802d00ee17d431b8a1b01a202842138bcd134628ac25b401b95823a9c1d48b0108ea15440428c6f021a3adc21e8cc3004a1cec1948cdf19ea1abc659801b0652003466a873b19be343400881910596001401d8d4d156e01dc11381d503c6314c60d839305b6035a00dc81706462d740178011010a3adc1d4819100120b2c08d8abf18de2c043758e27001a38f400386150076353455e895507260d3c55c8c530efe28d45f7802b0a4627e46008dd7003500be1b38d3f1bae22a44fe8b8718562de40178009157e0034003861500762af43bf803517de3b1c76489d3178500d638d80f4805f2ae416d80ce805b00ec6a68d0d0012003466a837d1a2e1abc65987db059600440c8811b157e389c71e8abd011e2ada00fc32919be35341df8742803333543ed8b0114f201dc04740138012003466a8d0d06fa001c01d8d4d00262a3c00c8cc3160229e439d832913ae337c65980770012003466a87db059600440c8811b1c4e2afc71e803b1a9a2af40478ab68033007c11b8009059600440c8811b000a2adc06d802d07520f5c0268003161a006428b8408805b) (ReplayFast.packedGroup 3 0x22143f5894515e200cc2648c450a0600c4433835d160207e2001c00100722afc3758e3d0022002c0c881491c4e00ec6a68d0d001e33541be897918aa345c3578cb30bb227f46f58dd70085000600a8ac108ea008c1838abf01b60004004800d000e1854008803b157a2adc001866b0ec600140098023060e2afc0008009001a00ec55e80030cd6001421c801515820ea406d82cb000e185449d89371272306c55c877f002e1dfc3358abf024a2e7c03c4017823229ec5338a7508c213340c980170865004e13a813100262d0452e8a570f661eac58689630efe02e403c8957099a2f2c21985cf0a59004e00a8ac1000a)) (q (ReplayFast.packedGroup 1 0x52400183a91582003c66a89790d5a0df462a89d71a2e32cc0188026800700040088191029200e455f80070c2a2adc00787cf12f22ae40018e650136) (ReplayFast.packedGroup 0 0x2b14561803b1a9a0044000800b0072343455f81910dd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404800080a0000000a0001000000004000040084000000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404800080a0000000a0001000000004000040084000000020000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404800080a0000000a0001000000004000040084000000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 86, 91, 102, 122, 156, 173, 175, 205, 207, 215, 231, 234, 242] 0x404800080a0000000a0001000000004000040084000000020000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
