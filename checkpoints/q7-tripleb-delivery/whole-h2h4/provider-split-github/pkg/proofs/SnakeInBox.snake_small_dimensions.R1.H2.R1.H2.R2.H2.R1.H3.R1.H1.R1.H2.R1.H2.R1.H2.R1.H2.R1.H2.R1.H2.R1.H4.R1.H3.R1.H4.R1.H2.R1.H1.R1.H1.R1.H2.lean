import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0xee1bc33827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c437831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ee2dc59837) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x131832))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762744d893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd0d9a244)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be344678cb)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b45282d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x120810)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11f80e)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b43284d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb4d62234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd45a1246)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15629451883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x121892)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5b036)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c434831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4888f) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d432835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd259d338)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac3182b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744c821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1922a444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10c15f) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7)) (.fork (leaf 0x1d22a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbbd702de)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2844e895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758723e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4780f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda17426845) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4346)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c62cc51883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da39462865)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x17e2dc598a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc5388f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xce19431823) (leaf 0xced96242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x6b056)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xdcdb2362)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462855)) (.fork (leaf 0x1021c436851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244)) (leaf 0x37c3f8600bf1742d85703e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6388f)) (.fork (leaf 0x104169) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844f891) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45682d) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc9d8c240)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4578ad) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422744a88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219c32849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc658523e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234467891)) (.fork (leaf 0xda1942682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb5d64234)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1722d41c835)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd55a3246)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1141f7)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19626c45883) (leaf 0x118629450))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x6704e)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16625449883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11d88a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x103145) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc5388f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17627c4d893) (leaf 0x140850))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x123816)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13623445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5602c)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63b47586b)) (.fork (leaf 0x16228448889) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c4578a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdb5af24a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c69897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1131e9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x124818)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17e2dc59837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x114a27)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x122814)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c437869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x73066)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc0d7a2f2)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x110619268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436869) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11e88c)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744680d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd159b244)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6584f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f899) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120890)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x14224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141852))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a433865) (leaf 0x12781e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43282d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd4da2246)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x16629451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19623c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc59837) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcd593242)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6604c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x12e25449883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x11d80a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c457891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc5588b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d81b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x130830))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x87)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56831) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12589a)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc53827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea39452865)) (.fork (leaf 0x15a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc5382f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcf597242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x108a0f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x72064)) (.fork (leaf 0x15e2b45582b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x13a2644a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b448831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c436831) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc357f23c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2444788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb255d2b8)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xca58d240)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc56891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4e899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846e8d9)) (.fork (leaf 0x18622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234467851)) (.fork (leaf 0x1da1b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd5da4246)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16629c51883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1da394628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc2a835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x6a054)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c861) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d632c5586b)) (.fork (leaf 0x117195) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1c43684d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x123896)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1722dc598a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x121812)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5702e)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c658c7)) (.fork (leaf 0x1d21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762dc59893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc8589310)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63bc768eb)) (.fork (leaf 0x10d18f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1d9)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124898)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2344580d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc758e3)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x122894)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x79072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc157b2f4)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b454831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9653a830715c20c0a183c30714e90e6e3288a7a872f29bc06c846702ad0e4e45681c911650e065388a2b0e910dee06c840486eb1c6450989f482b7056c537436789b228c45384355917a0d5219ec33b067a08ea1adc351112a0d56460825286a72b5439541e794e207ac56381e686a329dc44881d911290cce199832f04750d3e186831304a10d2e7988f40854b0a946b14345854a35821a1c2a51abd0d061528d5c86730a946ad426d84da31ca195c26d18e10ca61368c6e864709b463642fd84da31aa06ec0dd18c90bee06e8c6285ef037463042f581ba317a179c0dd18b90a061408c4685df0a0462242ed8502310a175c28118810b661408c3e85af002c61b42d5852e2f9a169c29717c90b4614b8be2859f0a5c5f042c984fa2f12142c28517690b061428bb285130a245d3429b85122e92138cb97053609c45c442bd85362e1215cca6b0fed0ade533858c855b1f9453d42ab9426162439542a98dc6192435842a78c4a189c54542a59aae00046ac415782ae29ba151c925124e0912150ca7305ba00b4172429f94da1ac457f86ae85172ef45df80618b16018453b42838b4229e2140cc3b04b230f206ecc5918b6036e06d865b14e2037453e40db94de036c53e427b98922afc625426f98ea31dc07fc0ff021629b433d8a6e84db319c12e8c6884d330a46138ab717fd026e04d8c128017002c6118c1304d6002c1468297184609a45eb8be717ee002c14b827d184609a46128c0b181a2ffc5f98be5053e2f52135cab317d509a66098bcd15522f3a005c2a104da0a5c5f4828d17b60a2c5e5828517760a0c135826f04f60a04134800b1e7e3cf45a5400b80162d62134c26916cd0a061408b7084f709ec5bf426f84de2e3a135c26b173d0a0e1418bac84db0a5c146827d050a0a245fd8bfd17d62f9c5eb8bd9179e2f1c5da8ba7054609c41368b8717122e0c5bb80e916e90a8e5cb860717250a8614b828d04fa303c6088bff053a2fdc5f38bd9053f2f145de8aa3177d0a765ff8aad17d50a6e14d8b7304aa2dd214dc26d16ed0a5e5ee825b17bd0a3613e828b179109f6146829704fa09c41368b9917362e4c5c38b8917062ddc0738b74852f0a245d4428d850a2eda145c28b05120a0c5d5428b850a2ee2144cba100062e8a142cbaf04ae2ec2141c26b04fa2e72135c26f04d62e32137c27b04de2df213dc28104f62dba140c28105063cf479d8b488507002c5ab428184d22d9213ec26b04e22e2a135c26f04d62dea137c27b04de2db213dc27b04fa3cec79c8b4684fb002c5aa427b84d22d8a138c26b04da2de2135c26f04d62daa137c26f04e23ce479b8b4484e3002c5a9426f84d22d82136c26b16d209b41378f351e662d02137c00b169d09b61348b5c84d709ac1368f371e6a2d0a136c00b16a109ae5af826994d22d6a005ca65169900260048afd0015099e0048afb001509960048af9001509860048af70015097e0048aef0015001e0048ad9001500160028a9b000d09760028a99000d096e0028a97000d000e0028a95000d00060008a93000509660008a910005095e0008a8f000509560008a8d0005094e5358a67150d09465348a65150909165338a6b150508ee5328a69150108d6530800a8467297c0054231947a002a10dca3b0015086651c800a842328dc00541fd9386002a0fbc9bf00150786406800683bf202400341dd900e001a0ecc805000d0756400800683931ffc00341c78ffa001a0dfc7fb000d06f63eb8002836f1f5400141ad8fa6000a0d3c7cf001506963378006833719b400341858cd2001a0c1c667000d0606332800682ff198c003417b8cc2001a0acc65f000d055631b800282a318d4001414f8c66000a0a5c631000505263178002828f16cc00341458b62001a09cc5ad000d04ce2d58006826316a4003412f8b4a001a096c5a3000d04ae2bb8002824715d400141218ae6000a08ec56b000d046e2b48006822f159400341158ac6001a089c561000d040629a800281e314cc00140eb8a5e000a074c52d0005039e295800281cb001c294800481c7001c293800481c3001c292800481bf001c2918004818f001c29080048187001c28f80048183000c28e8000817f000c28d80008177000c28c80008173000c28b8000816f000c28a80008167000c28980008157142400440a989d20022053c4e70011029627280088147138400440a18912002204fc487001102761d7800881330eac004408f855a0012046c2ab000902261548004810f0a9c002407f854a001203ec2a3000901ee150800480f30a7c0024077853a001203ac29b000901ce138800080e309bc000406f84d20002036c265000101ae12f800880d30974004406781d20012032c0e70009018e070800480bb037c002405b8156000202cc0a90001015e053800080ab0294000405380fe0012028c07d0009013e03d8004809b01e4002404b80ee0012024c0750009011e0398004808b01c4002404380de001201cc06d000900de02b8004805f0154002402d80a60012015c051000900a60278004804f0134002402580960012011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0xfd600483f48a1b095c1f2450794fa28ac516837b14e10aa61548a6c89e309243e244ed9852187c613446b88d600241cf84f10a19099e2fb8b090bf904fe1c88267088613b4283413d94da04f455d813e8a6b161c12d877711b216d21c9c39314f1020612d80808a671b645374405880a29f2298c74d14e114be3a78a708a5b1d2c5384007800e1f42295c6dd14dd0d661ac8a768a5300043ed452784c2272a292c94114f5148e1328a3e8a43099c283451f84b616d228ec8b514f1146e4578a788a3322dc53c4517912629da139c00104e5145644a8a768a270964056435d86ba29da1b0c36114ed0ec612f83b086bf0d7c53b42dd85ba29ca0aec15d14dd0b6e16d8a728a23101c53e440f881e29f2206c40d14f9102e2058a7c8287050c5364141828229b2287c2590c7507960f28a7084c7001c13141e983d229c2180c30114e90b961728a7285c70b8c53942df85be29ca285c94314f514264a28a7a8a0b1abc53645038d5229b227dc6b114d913de3558a6c89d3251c53d44e784ce296a184c30914e90bfe17f8a7489a722cc53c42ed915a29e2168c93d14f50a2612b857884d70024286408585da02146188c270c3e30a2042c4d305a2304c13582d11826134c0428289180a2fb4167848d05160b0414d84b3057a2e0454e8b8284d72ffc601826b051102160428bea89cb38842188e22827704ec53644e38e0e0d52270ca6f020a034c0ab44df99561bac65644d9849215640a986de896712cc5ca42d185a2306a24ec49d1e09135e24e8f0289a70b4460e428b85162f02246c48d17a113365398031006e0b7a264c2b314e9131e76f8ee108ee29f218acdcd062a373a262ccfd0eba33fa260ce211186388a25fccfd0ec633fa03eca7305ba01f416f44bb8dee05f412984b9800a094225acd3d049234ea204cd0b1a1a33f467f8cf115ae33a21d1c74914e10b861708a7287370364206415f82be29ba1c5c8bf11762a2a18fca7103da07a2182c38b073a0e2216bca710b3e0e02169c46f01e610ea164c67f0d0a0912124c2490f8229c20d5c1ab035208ea14ec3a107460a5e2cf8608851b0dac4618a7685030c1453a427d8d261a54122427b881229f2136c2550a6d0376347868904890316062839b14d9026e6e6831f1b9d002e13d84b504da03741428c5705020b4c164800b04fa0a3414b8c37184e30e414e809b17d630a42ed8bbe81372f145ec809b17d630a42ff8bce81372f9c5ea8be517f2302c04d8c1e85930b245f982d704d2301a169c2d704d20b4c6058c21001630e225ac26f190109ee64a8c93096a320c13d8c84896b0a1462982fb06560bbe1378c7e850b0bbc25a82d118420a141698c0c896b30d41688c1b182630cc6148ab9184d0b461428c09180e0a74144c27117dd0a1613882c917e909c616884b509720a1414484b304e112e61458bc2896b12345e944b394ea12cc5c98559172112ce5378b9300822e42258cd49000e352a255cd85000a361a252ca731b260afc6ca44a19cb60fdc72e449f94e6127c53d8ed5135a3b5a24fca6d1daa116c76b449d94f63c045088efe89373c841338f2285ab3ca40048f2a85a70b245fc82d5091a0a345eb42c985a6126c14582c8893712345ea449994ea35e46bb829914f9125e0f881cf00be23cc53b41e383c629c224ac0cf02ca057a248ccfd041a33fa246cbcd05062f3a245ca0f0e2227ea244c5410d65121e2c1872a890b246c4d28996890716e429e8536890324543fc44398b6e16e4122441b9d66106c75a41c9839206fc53b8439166a225a23fca7b12862ca44a24439911e29da196ca6f0872056436c4325865a0c94128447d94e6116c150447b94e20344220447393e62cd44fd41eb83d629c2236c053009a0732234c993163a266a231ca1114f511863da860888bf247448f824488bb1ab4536412f8c1a04bc22bc61904a5062e0c4818b0475115621e84431511114e55281d088a307bc05e81d2855f29d41fb83088153283422540a7800a02a405382ae889f29dc44a8b29112d04be306812f0c11112e4488a76889324fc53d444183de07a221fc1f104a110e636a8a6e886f1c143808a8a886b1c0c3848a8a874f21ec1d344338eca1d7c545443191a6233412943fb8f6a0fea212c8b114f10c0e1818a7487eb242c1fa44239962331a20cccfd03ea33fa20bc8b7161a22c220ac89914ed053e091814f04890f0651183c0882719f4208c6450c750fd63e183f48807281c54544019dd2098477543ff9be2381a1fece6904be39aa1fccf0b07f10fee3cc85bb14a21a0c1ea879287db29d4237830287d717742f383ed07d50f661ec8f1487f30f6478943f7922629e21faca4914c50fce30783ed960218421f5c5dd0bce183a1f4ca6d0d5a060435543e78d0629444cc43e58b6e15e21f1c64b04a50f8653a846f06090f7e537846f02b50f7637286e915150f6e4678a8a87b33c3c1328f1087af1b0435e83c287ab1ca43938244877321d41dc43d38bc617b430743cf948e298a1e1c6091622182a1e0ca2915150efe392872304890ef63cc85bb0be90eee33c899c877321cc122416182c229ba1dbca710ea22c943a543b58daa2c6436b43b38bea2c442f94145828a094a1d7ca6d0d562c6435443ad9442289c54543ab94f222d459b88ae87530784129435b86b629da1d3c8790489) (ReplayFast.packedGroup 6 0x32b214dccfd0ece33fa138c4df19321572134c27104d20a6a356cdd70d5736ac6e046a999561bfc65646a58c920aae3d082aa8d473acc4ac8eb482db32ac0b68cac8c7f0a8c31f4417882e29e213dca7d04f62b8420646a191821654269468b9d223a9a343c76b04a51a06177832a8cff32ac37b8cac8cfb33c433dccd319b518f6164863c852b33f43b58cfe8267051c099851482f714bc0bd83a28273105409c844a833f0a54176419d833a067c11d4191831e064411d46719bee37fa337c4dd14f918f631e850e8cdb28ac2cf82d702f614ba335c9f9167e27da334c50f048918fe122863f0a1d199e70c8e2e8ccb35941438d66852b0a54139411d89ee047427d46638592264a330ce950cbf3aac75f428d851a094232ec5d50ae60f642bb82ef07f20caa32dc75904a519461268a888c87336c678414594f2167c2698393028a183a320c00104890616224818509d118ee3098b0d0c1918e630b85950c1d18de2cd82888c6b16243d085f48c671e6431942ad94f61114536864f135a1422143c2ad050e29da319c6750f2518c6340867d048918be11d818b0c4918b6124862b85061822314c0b50c4f03542894625816a03b4289447d854211f44d68a6c8c2b161430b85f883bb14240ee84488c171a0c3c946078476062c0564605941e27d209eca6d02d200c409e45ed896e17b44fa45ff84f209ca2f9c0d30a2517c61e683cb047517be0b2816904a117b65088a7a859b283448d89f485970b2c166823a8bd324844918244833306642f3c0b50395178e75b848c8bc33a3475143419cfa39441a045df9c4e38ea2eec3391c2d176e6fd8e168b1f37ec70845879ba637a22b7c2c11b7915b66d38dbc8963369c6e144a5896212922b5cd031a2d15a66818d1c8acf127c676456599ae33b22b1ccd719e50bf617e8cc684df09bc65145619912328a2afc26f193915766448c9c8aaf155475c856f1d411556250856f1d49128625085550ada39fa250c4a11d1d15562a883410ad6394a2a8c54d0ad238f22a6c4990ace38a224cc3390aca384a19cc3390ac637f219cc2f50ac237aa17ac2f50abe375217ac2c10aba36fa160c49905820bd419c8d6c893312646d442c18a960b042ab8d2e8a97151c2aa8d188a8f12ec2a88d048977127c2a68cee893f127c2a58cd8893f0bf42a38cc885fb0bcc17e8cb285e709bc1798c9e84df0b641378c8a87cb1bc40bc84ba84af21d42be82570e36166c1f2441384b2248c3938412893b1f2c2c7449b94ae1fa2138c2710b0d0a6e1388c170536127c61742d984e20b6424d8c188803100424e45758aea12722bcc4010af117562ba85788b9b3ac476245c99d5e3b122e3ceb11d8517167578ec28b833a1474d45b79d0a3a622dace47068916ce70f8e348b63387471a45af9c3e38ca2d6ce1d1c6516ae6f88e088b5337246ef45a79b9637822d2c3291b6512ae2558db2854b348c15245a39a4a0a922adcd250ab5168667d8d0e8b3b33e4687459199f634422c6cccf19c5002e0058cbe8b17002c65e4587982e0b62138c58704e22fc22c3cbed18090b5678c82d486573c5c16a42fb9e323c72177cf171e3902160428ca6857b0214652400b810a002c6544285857a3232042c58705de0cac17d8085050a31522c3c2bd1921160615e8c8e85ab3c6c16a43d99e1a0f6224ecefd093915e677d849c89af3be426b45779dee135a200ced3080115d6768840089673b3c25945739d9a12ca246cecb091915c6764848c8adf3a2c250c56d1cf50d1672c83448687395c1a143fd9caa0ff42508e6287fb0ff4738456d8ad615b472784a11cbd15b61fe8e6c8ad738e42b4ce250acf383c2b2cdf90ac7379c2b0cdd10abf36ec2aec4991b490ca66b98328895735d419443239ae20c8a17bcd6f05ed12966b582f489330ce425284ab1ad212646bd44ab89563622252c4a51b2d0a9669b82a48ab734e415242eb9a6a0baa25acd3305d50b3e69882ce896334b416043398aae0ce42588d2b096a34fa258c4b11a99155e68a85559a021546675854d99aa152e6628547995e0bf664d82f384de321a16ccc2d053509be24f826f05fa0bcc6268c2b05b109be1378c78893f305424dcbed18010a2e5c1828a86972e0414542d586960b5424d8f2685ab0b54797434b8696127c24d8f24893f0b54796440188023b9c24f8edc8803100477844b389663b9424f8eda89671004777448d891a3b8c24f8ed8891b10047764345868a1284733434587fa39d21a1c343094239921a1c3fd1ce50d061a084a11cc10d061fe8e6e86530ca41a084991b050d062558d90865312946cf432386460ca424c8d80865312ac6c74323894a367217bc2f7064612646bf43238956363217bc4a51b350bd617a82f7093235f217bc4ab1b150bd62528d98854b0a9417a84b51a8d0bd62588d5485d70d1417584b51a890bae2588d52859f0d0c16784b51a850b3e2588d5085830d0416084b51a810b062588d4e857b0af4194808518a20bda15ec26f18f90a6e14d832305ea0bac627429b84de31ea145c2cf091a0a2c160829b057a12ca0d3ca6f0f5e18340d386d6815b096408280d3015914fe4cc847714e9122653686e7091114e653689a50ca21ac229bc1ef017a114c228448384aa120a208c2590821110653880cd08810f3e12c810301aa02b2004c009079d))) (q (ReplayFast.packedGroup 6 0x217c51584d2905b025411d482b8a860b72414c39f09e60e22413ca6d0a7a1ea2412c6470a1d208e538824301a607aa088c54f022120860d086b6903f1c443e94803900629ea40ec45f08d116d62da85b6902f368c6d546f585e60bf4211816d192d156637a8a79098229da020c0410ab229ba01cc039008a073a40ace2b10271e3c71f83fc9023253c75a480f995610d4656404f809a014c0e740498092013c0e7480d8bf22bfc2fd46b38dce1aca405c7b30f25138e6558cad0d52138a404c88911161122403c19b04a51bd671083711c4517367438e911d5a17342ea83d90dea0fe42bb87378e6e15ca402ca1b09cd177e22f87e10a51172e2ef83408b2f23cc477414194da050c54f81408a6329c42cb876b0a5e2c5c29840838b962fac1348c130e92020c5ff82d881f703dc07d823a9007193c4d28448857f0afc539480181120942025c1cb009607423ffca7119ce13143feccf11a0d0b2e04982ca8cc315cc3c68660892b1254537455b8ab629da004c7c3001110fe0f7843e8ff70cc425b84a28ff3101403d840c8fef29ec32584488feb29bc37186570a551fce4d889b707151fc6538811502f605123b6c86d10e2091225fccfd19fe12fc3b68a8a866f0cdc158c27905621aea204cd0d0812339c67841a38342068c4f9429b85360a54129441d883a2a2233bc67709051d8e67e876319fd0a6614c8a7c899b29cc1708adb05bd01f603e84cd04a11fb63c68e948fd309fc12847e58a3229f406b827a8fbb161412947db94fa119c20247d994fa119c20647d7883e29f2313c1050c4d0b4606282d08fab1c843e9ca2b13fd0a1e1438a7284bf097c54543a38f660e8a3e6c7cd14f50f7e53a8a6f007611bc181803707bd1f463cc80b514d91f3e28c800304a11f362928b1509d11f2e1a783088f8b283c4ff47c194e207a455381e4863b0c7454447bd945629f43c48a708f73017c1ae47b789aa19bc4fd46378b9e18da0bec66f14f221bc4fc4179995632b40bc817d04a1115e30b84568f6329cc13f82e48f5702c406585128f5329b432789a509ed01060208a7485330a6453a42db94e60b6c57182e28f4729bc067816502b91b1e53b86c70a2d19761a58ead0b9a1cdc32e479b869619722bac34b0ae9155637c87010516199426385548b6b1be42da43418e021be41a045e38696178a2b8c34b0ae1128626387010df20a2c33284a11d510ff637c83fc8b03131c2c044a58cca1292160c4c70cca0a2c1608dc285ef199417b4547898e0a2c2a38d1c8647199419145a58cca169215ec4c705790a16263828484df0a2c263826e810b131c04243398516199426383391c2115be14584c70cca15ba2b3c4c70516159a25dc4c7051612ea24cc28b0cca131c24c42f58516131c33282f51bd1157e14584c70abd152e263828b0a951e5e14584c70a8e345a17ec4c705160bf2179c4c705160bca16cc4c705160b62134c4c7051609a224fc4c70516127c679458d801616322eec4c70cca0a2c2ee45d586961752200c34b080115e61a5857889670d2c2594573869615ca2e0c7010b8116de38085b686871be41a143458df239241a2478f8e023a023c6c7011d051e2606b85128eff1e5c3ad41078206041c11d477b94fa1de606c81e88b732ad411341118b721a3c136410f821e044411d47778e2e1c445388243156a089a3bac4191a151da64cf89a315151b5606f8549025d122653684890a821b9c36a47638ef21dd4129475f8e3e0ec4544475b8f6a1a343c9475590d221ac122475188ce03540ab46d5962a11722adc8f30da912ae67e820b19fd0bae33286f90e020d2c5388ce90832159468385691a420bac2ad8323095636bc2d48dc507fe376c2d68def0b6a380c2db8e190b8a38bc2ea8e4307b20d0c37a8e8307f23a542bb8eab1d7e15ca3a7c53f14f91d363908a2b13e51d2e2cb84248e9330a430f8c268e8f16fc5f54745818a193c0e947418bd209143f089488e7f17a437982448e77042439cc243044d1cde7608e9f1d4d1cd675985191d691cc614584c705e6108c17e84df19311cae48d8a4f13f91c7e187831115111c761a7829106111a863508a788a77151429d826c8e2b29bc121871381b2057a387cdb914ea376c6ee83151b8236846d5470b9bae376418a8da10ad91c261ec857707f21bd2382c42114f91bce53d8a0d0b171f84224400b898e162c3828c970e061bcc0054705857a002a381c16d19051c0673b89291cf1131e62480c518950d2e2638a7485171c04145854306951c065368a73069600d414546658cca29ca37cce4d0732392a37acf1f05a91bce14280848b33173c2cc82888dbf03f436ec46508751b6e26f8c848ba71194202451d83b206fc28e451992b2255c129410b8212042c4c94479848a03742e9854f04d9077e23c84671335071e527891b13fd03a60ef81c70a31039e07480e70c11045630781150c111b66515866a8bef2c1c2fb46d78c36187454545938c2e164c30946d58b12112a363cb0908291b0630b85930c1d1af6233843a8a1b1664286465394de00f4537847501b2041c0ab463f848a0374329863e8d770a4c13943998d760e6453946bb91f629da35cc08f06e20942311c59f07850ed61da8a6e8c43188c3108a8a86330c6412846b789aa128a359c6e304a51ac653c8a2b0b3e0bb2357ccab02ea) (q (ReplayFast.packedGroup 6 0x19a41a086650516131c2a68e3a8b9b218c2e642eb8eba218c1754557921a1d1c398455590c61e6a246c90d0e8e1d74334855486971d7448687470cd20d2c26387010df219941458557091912863ae890d0e8e19a425045878eba161a160c90d0e8e19a416045478e8e24342a345ab8eba16aa1ffc75d07fd09be3a3826e86731d743a3890d0cd20ce22b7c747121a15ba2b3c747121a159a25dc747121a12ea24cc75d121a1d1c33484988abf1d1c2af454b8e8e24342a547978e8e24343cb42fd8e8e243417e42f38e8e0bca134c74704d1108e4868422893f24343a3849e8b1b24342c6400b921a002c6678ce48bbb1d7448687470cd217721ecc86307b10fe643183f8925b1d746f6492b921a3332493c90d199524963ae8dee8d4f00d4353813a84c721f4131492395620e2232dc7570cb50bd6486875d0e8e36e417a470990c615e438449218832339a032ca6d017a050403281d08c5b225c12d851883cb29c40688a7103de11ec31681e485a303142928b3b05a124666848cd30ac9245e4d286831325219e43382cc8b83191c2e04915921a1d1c2af84230e060bf2489c203151115a62b482ce921f21fc4c940cb8be2128a028c9a511b500be028802f100102be06580af0a25218e53e8f0709ba3c223aecde30eba378c53c88631bc91d7653b83351bc9102667b84088d231d740fd8a708417082c103825081eb1a4407a8a6e8a2b29dc42d88f30a292436660819519851dd65388ce919ea1dd2306c60d0bd609b245bcea71c5622da266c0310626133220ac8e711c21052330ce2f0cc1242e3f68eaa921300d416e49058ad6129201ac543006a29b2481c7af000d240621f825100be074a47eccfd03f233fa3feccd30832336c3fe476d83c2105a294c2450eda14a247dca7508de0b1c17f48ed8e8e304c3a482f283d710fc0f542d98e8e0b62474ccdd19e2201a472cd211bb612d446fc77f1b89198641f866084030d3c100871e85b31d2416c48dd87ee0eac2cf8a7891b72664597899691b32ad41c448d78be20f3a46ac0c508912316082810d0679230e2fd85f9101a00d411c813a90ab0e3442a43259b9a0c946e748bd859e341c68d48b980ca094245bc8131d2122d645a89f2913723cc44d4361830e16e2026c359009a0d8244dc58911350ff633483fd098e1994145854d1c810b3e33482ce865319a419444a58cd2129225ac6690969168e33485a2854b19a4152456f8cd215ba17ac66905e922d659189fc9167280436b487f90fe29ca3e9c86f0fa522c6020854f02ad22be06d86590fb629ba456ca1310be27da455cdc70e1d228e529886f13e5209648f882491431304706467b9a161024262867a9133118c50781ca912f1f5c3828250912b32ac3838cac900f106468347cf9d0e3a42290c7050f9d12be08e880709f5111e25785208633111c539409b9b9a373c04d83188fbb1f7453b48938a7a091242cc00504a51f3e3eb87ce8fbb1f741ad467394ee22f442c45d38ba629f21e4c0b7017619cc3228659079122464918410911f29d41a783e083db07cc0f68a8891170054007833c8f8329c40f780d10f81222638c871b0489220e4418a7c910f11dc2138998910711d41bd488190ba27ca43fc45b14f62694536485394de090c08483968f1b214c57f86148cd334a411c8d26810b1e3404285e9194102160428cb88bd332ac6568c99159a325a23bc47714f90f262f48668851f06241e48788804b009c012814280f301d403c835e811f023c043835e84e70a3c139437b94fa13541bd487d82d6059c54440818afe0a22024c251087e017c024804f0072020243dc99b1636264243ccc850ac229b465a8cb702da325c2ae48778a2a0e561ca8a728eab0acc3aa48718492090c297460b94a21ecc2dd860a90db16ec3c948699c5638b42608e0d0b1d0f6e46383da90cb29b4371864b09f521863d6861b0c25217643b8a7890b31f8c36348579d8e214453e44838172120a2a9c55305fd21561c88a888eab0e3c1c445df8eaa177a429c5850c2e17ea428c3c707921dea427c1d1109b2a940e9484b90ce198a241c2c90905210667e820719fd20de53b835f154a0d82416c81910360efa331ca0d0b6d16864d286628b2316842c88cfd19fe33d46748ad719cd170653d8a0f0891086e224821b0a1516de4fa8b2513f90d161a285c085ef0d142db42cf859e0bda15ec2bd19711e360428cba8b831e342e047a78f1a3a5a2a8c3fd1c4e3902194c3410cca0a2c263855086470c8c33283291b691e3e1918db08eff0c8c6d743fd87fa1e3a1a1ce4506851dee049882c89bb29e451884dd14e111de23b8a74847308e43d38a6c8e8328343a0475188be20da2efc0bf0bbd1cfe39f8a7a8dab16ec3bf4009936e00220bec4d502f919de5158a710cde1dea336c0c70da918de08287508c5319b453840ed81da18a21cdca7d09aa0e6a162c2c510810cde1e583368c4f153c33b441d90e218da20dceb31d6a106c20e44078792189a046ca7d00ee023420342b780c20ada3f3c28714ce1f9a2b0c5810ac1212640d88190489211e53d8a0d03b9211651589f890870f1c1e4823a90830f1c35d483f9c860d0a1bac92706e920f604a85f0907711642904839845e08a45444837848a037432c870d104920d648d8a0d13f920ce42f8a1310631c4436c482f94f2) (ReplayFast.packedGroup 6 0x65c0764a5b84e2296638189bc94af10fc3bc481190223aca526ca55109223ba525c53d077905fe0bf81a50a592926224814f089500fe020803f0c11291653884d501b2078a3bcca7109aa1de251fc44505a509c62b089bd04e22092462c64508910d5e3d98296867f0cfc1e28a7c867f13d4163846f06ae0cc419f88c5147e10ea1abc5a314e2022c27a85d70f320a1c4a28a7b141a269448d87f706ad28fe43f8a7901161e6414385bb128a29ec506891b147b1b1c3fb83549477041411d435794f20634143885f06aa1b1c1ab86b714f928e6124817a946f246c3ea4a359a0e12d2105c76710b2082a243c759090d28ce6ed85aa92d32ffc60989690e9228c648284c5064112fe25f8904945f1b5c1f94a2d852a0f9625583e4945301041d24a258dae184a44bc59f09a5177e53a8db9062a225a28fc5850a3d0b0e16185de85370a6c001873085f70bec16a47fb8ab2172a2aac5c50aa9037e0c687fa818f031c06f4a239c560d0a50fc24306c11e563ca85f894371e3c6e2475d9c5a0d0a07cc0f90eb9029604e80a485df0bbc19547ff8ffe25b2377c65704a51bb637686ef151528662b48daa942f1fbc1294a1584d21572508cddb11ed278e705858e93870cec3bd473981de1ce2263cdc51bb616ac2d684c69373241425848f99c36176c47c45558aaa38ac4e18ebe92bb03bc4f144c79b8223dc4da8e19098d251e74385e08f83334c66d85630f810c9e70d8e2e8643334c25d890512421e5a100c1ed064e0c820ffc20103fe1c7a3eec0e101861f72489ccfd19fe124448943e587ca32aa45bc8b71d7524ae07b86a6924f3acc2908eb48de332ac3788cac91af1e9c2e647d3949e20b43e9460b808218222efc33b0d75147e12983550a3d143605f80b30a1906a60d4801111ad030605c80c10bbd168e3cc860a8793030439183c88647168c19142a5854a0c8a2d2c5a30b49249615285a485f70f6417d42ef87b20bba2d5c9250b5524664928e0491ef249470142bd857a24aa042c085125512d669084b4904b32dc493477794a2251a23cc84908f118fe444863e8d4f06244dc45878b0e29b2266c4cd14e5116e22d86a6890702cc2414459832a1dda11bc459046d1c36386882485a30b4453d488790fe221a31bc63714dd0ae614c82b891d323dc48c456b91d22462252c56b0949198670c866091f338bc715895c874729c42cf83a2900b23e440247978f2e1292505cdc51bb51c262da8e2f0e11282621f81e8940b078c02281e8930b341c2b448f7930a23a2190c321087d1c067058e1481bf037c380454791ee2a2a167c547059d280e1fb88d886c308b41b049ef9c02382c70a49eb9c1638624f1c22d0326089a4f0c5950a3d1be622b86f9025d197e2e2865e93b3108c2b1456b8ace10642b549d786621d52456c8891159272e0bf84568deb23cc2de86f490f321e4493492d9bb224b24c2c9cb1a0d02960528a888d5b1ab44c249d181a209424e6c34f12bd272e2628ce8938f271c252480797fe32145368c130e920ff20fdc80714e107e667e8cff0ec607ec0fc84b893931e9c75549c78ae215aa4e2cda314e629d46dc8315129d270e75583430fd9046e08d85f493830acc53a49bf990a29b45378c9902da26ca44bcdc113691f0648c84191a0d0c7e1e683cb0ef509065388241063d131e7178dff107e38541a28815098d13ae68f84b487233acc44b8eb4846f13ac1c8823683cb1f040f24801806e20024deccb5124d26ee18687b08cc7246c3314981930212924dcc0b50f110f961f28cac936b375c4964321864207b24d9c55d0845256e71785b5107e256a0e7c1cd1576073a4d7ca6d0ef602d40a049ad884633724d0c5850a3d15c6211856489af15c41fcc4d707f1266e3b48998932f36b46e049958aca24124c3cdd7130b24b46ff470b8e1624b20a0ca6d045a03bc0a049838e62001414d498199ce29c45ff8c1312d21d243cb856b098a334a4bbccab195a05e412d86f09233337467387ff19e224624baca0d13fd25b668d82ce92d32ffc60987490acd1c2641f85c50fda3aac75f85730e11257e4af8a72888f29cc15988550e3e0b8a11bc237088d259e18982e292cb1ab4496495f85ca2a7c171454b8a9612924aec2f70686256e2e287ed0cbf197c2aa49539d6618b475a45878dc6192c282456f8ade0bd42c38951862a36824a7c56d0b0d1a4667e869119fd14361df850c929b0a2c24c8e0d0982172a4a4c0c509ed251e1ea875a928b150430c82668c171c8430549438e46250632c850e927f1b5c133493d94da19e44d28864927708fc11482269273115c133474b94f223043a5493794da1b9c2a0845c90c7325c4318a6e8237046c2fc46ad9b7229d45398da3062a1ab2412c6890cb22092431c55f10c5113e1aa8585089d24d62598708926702540c849318c2a094a486c1870e7515de25985e30802135c2bb486388461b6c1fe470b9b7229d46d68dc10e151f3e2bf850c8f371f8c22b46f18de21bdc129475d816a0a3a3a3c66f09aa27f2398ccfd041633fa380c4570cda152437ccb0d0c251bd64248681920e23ba334c0b50a25199612d82528cbb15bc2c3422b845608fc113457787b20fe4340454d8aee0fe2263c8630f4e19743e743fd921a1d1c37a43418eba24343a383fc86531d743a3890d06510a2e3ae8747121a)))) (q (q (ReplayFast.packedGroup 6 0x424124824d041e085c11f88710702188c06d8151029201040ae836d013229dc25e820d0222074403181748133026422a8a7280cf3b1c233810d0212019c0a5814914f610445368ec7088a29ca033c00510fe167c7638467013218dc43f8ec701b605444d0815f02ce1ee406d83f714ee02ac45787d9075601b403386b9106d1ee63dc81110bde05d4536816f053d1ee6763845514e518de28782c914da1114539420988ae183c3088041041218dc763844514e518de53682c9112229ea21cc8d9071e29ca1b7c22d0b3e1eec1c082d70ea60d840c381f504ef294447481d084e7195431e417184ee09ca0b3c16702e20a7a04cc3f7013220dc1d5828703c2142a1b6c36d14da251a1b6c44514e505d612885ef02ea0a7a088ca77097a0db43dc40f181223b1c07882bb14e503c6437885f14ee21741b78873016e217c53b885d1d8e10e453e83f701e211dc4bf897312c625f453a88dd022229ca1b7c8d9071e29ca088cec7093a26cc0498a6d0ef6043c313853b090629bc02080d50c6e057412482170d82101c062829f0dfe094c0f081d90a1503c653a80f110e63b1c53e8875059229d4536849d14e503c61fb8873016e217c53b885d1d8e13f421c825514fa0e7c46e80f114fa3b1c24e8a7281e329b42d1853d0222217c42e886f14ee3b1c27e8873016e10e45368465060a167c12486230d820454078854f14de08fc539838f10a2043453d887f08aa246c1b7899d106e274c3f54111822225bc0788a73053a1eec5378109136606443bd82271292101a088c53d1d8e21740888483008218dc3bd82c504f229ca4a4c239129126ce13c82c48fd70a1c1d4449d89fa21441b342b7856e12743f543818492090c1c049a994ee12dc1988358839f073c53e49a182be009c0ab49959236245a33dc67b10f119d6536867510c9251e53d864f141e07720f5c1eb14e11d364378397872e2cf43a649218c9e283c28448d794de29c423a80d902ae00ec01f843f0506079a3fbcef311ad1d6e528875a87531fdc1d484e8839f0a44441405f869e07fc02f81ce9227386c2d985b50b8a175417d854d0ae63afc75587ed107e23e63808e3091d3118c25b89fa91a3061c1168536867f0cfc53c48c9937a137c43c48c5992e29bc5368c8309be26ca212c4d314fe109244bc8c911a22a2a19cc7250b310a2e19c85cb051621b62608df68f8b09d413945e38bc2178a3cbc49f12d91bae71688128d5f1c5c3e2468186de115222fc4e50b950d8e53d881b1092117c462404f80be013c1b1449194de03bc248467b8b0229bc64c8ca114b518ce66d877519ee19ea028c0ff00a105be375816f14dd150e1598a72893f0b642c08ca1137a337424f88e9059d10a6537815f0ff217ba211c9a51325060e0c1852487db33a43cb43a7874e293c4fa43e991ee16bc47c417994f2241c44b4087995632b40bc8a6d09be29bc35780868743334c5388ce908320ce21c6ccd314e233a420c8994859f0b642c08ca1137a157421187c119a612ec16789210ad10d9e22286de848329e412084d514e2167c43e433f87ee0e8431c431d8966251c75e402b858e00aa18dc7b50c650c5e489831706350b8642d868080ef0c0c03b82fe84cf19dc53c426185320bfa104c249041109061b38a7883e727d44fe81950ced00ae53d83ed141a294418e892907d216dc5388243011629ec1f68a0d14a20c7449483e90b6e27d40ca89fd14e219bc53c8a7d01b209041278a27144216ec3cc880514e60cfc2378677088207c40f9834f05c2099c01587990b76251453d82670c2e1b5c28c89a90f9a11fc3f1864b10d900ae36b851104c20a4442a843f05ca0b6c01d84290056058a170c54305c20b6c1c68454827f130c09f43e990be29e218ec68307da29e42378a5101162a345478a91144e288453d8a7d052228342dd8a83072e29c406c8799100a0b344d082430e4e1ca43f087e30cee09140f8843f0a7a00ec133886d063a1b5c4d483e8952320d453d4a8f87da29ec5288a79151a11bc2838834951b217c53c4a8788ae2032542c3d513e92a0e1cb818714e126ae26781e8900b26ac40247938afe20321f6c3ed078a29f21f6ca730f2611bc086843d088629c4121818d14fa0dec3bc8291049e07fc21f81ed00760e741f647938f6629443cc85d70d061e4c39041ff861a0c4c0ff4a81887e19da43ec1150289124643e815e82e705cc0b1431d81e617bc0b1431b99fa33fc248873104060c6c18e46518d5222541294205847e19420ffc20503fd29fe14c82ae94d71a8c227873494d3011c12846cb8d961fc2533c03b06260fb2532c59f14e1297e38f845505c927960ea87cc927312bc284486d8f3224e2422c79910d90e5e3908844821b04244f2403d821a08ec01e839693cb13f421d433f94be0cfc5288a7d01160a1c42889a0810f05bc1284075810e01d24d0c2430b761e644a28a7914f629f406c8a0d10be0b340ca872114ca19bc4f2867704f6078c3e681f50506146446086171341299653c885f106a29ea531c03b0605298653d8449934a246c224470985321ac203ac0750a2111ae6d588ab1b8e23dc2d38e190b5616cc384424f89b6093c2354a5f94e2168a52ec299082d28ee1fb83a10fe10c2e128834f00760c2a365c299110504360868a3a8413036c3658156840b0824102825081db) (q (ReplayFast.packedGroup 6 0x27cc4fa861d0c360844201415994ea024c04a806111d60e0c47383770afa16240ad89291036206442482590ef601bc1ac846314fa17c40ac415b9032206c53b8383057e091412c877b14e609e435d8a7c82b322244fa412d8c2e04b4308414394ea0afc51f8a72823b294436a40f1818a191c0e8402d805a050a055cebb1de624d204cca7d081e2b1c2054047808e29ca033c2391219011e0238067013229ba04ece230ab20a3204ccec7088a3b1c15d815a80cf21cc43a809d048a29b429e8067008e29c453d887310be21744378875013a02640788a6d059229dc12289a50f3229d427b80c51d8e0aec1c788d9015626cc53e40f194da2694164824514de3b1c15d8a77071e13f446c853d14ea243411c84f7018a02ac4d98a7c815729bc763846f0486024c12a877b0c0e138421582f105c9026653d8a6d134a21cc43a82c9013a09140238a6f10de3b1c15d885f14ee0e3c0338a7110ba09fc13c853d14ea11bc055806714e2217c53b827910e621d404e824504aa29ec53682c90a7a05240c5804714de3b1c53a846f04fe2694121879901321174062877b0212085406989a102be05bc48040ab89fa1dec084824310520c1448680d31342057c11c845d02de05dc128811110710276439885f10ba2cdc43a806714e229ec12c804714de246c76382bb14ee0e3c3bd8109048609e404e8a5104fa1c9c41b88e9009a02ac222817514f902ae7638a6d134a1914209879909f602ac27b80db084e00d40af82db02de200204ecec7008e29bc084806714e221d4439809d0592287c536409d90be29dc4378ec710ba09643bd827905760e3c46c83f700ce29c40238a6f0486042427e8b3701e229ec2df891b030e20dc4868a1f047229b44d2864509ee047414f803510560b6c213842b011217fc14c816701b605644d08431013a07aa0b3ca7d1122214c38a89db00821bfc0ee8276813b0a0c28d4047808e0964763885f14ee21743bd8a75136629f2023c87310ea03747438a7b01e2304c1348581010a002c4378ec70576217c53b838f00ce33a45388e371bee217412282550a9e368c023842f085a21fc2158445087a110c1c48a6d19060fdc26f827119c21dd42c885a50126022c04b8bff02ce1d2429e8cd30ffa155c53a8db90b0e10640c384b50aca0c5441483050b5202743bf856903da382c1ff8dc51b5608fc53684890dce08e41068504847f16b46ed85df04ee16d447b8dff13d6038c53e8e151c5e1cd44d98e2b107e08ec40987ed0f123a442e380c51d5a0ebc75f82390f3208fa023ca7b008e21cc43a824501ba3b1c15d808b012e059c5368a7d093a29d213bc45704a6165430841679236269432787a1128e14f435a86b30c2e160c2fe40479b4603c47438c1304d21604042800b10de3b1c15d885f14ee0e3c0338ce914e238dc6fb885d19a610640518cdf0b3a33d468585a5008e097400c801d010e0e4427e88d90116234404b83f717fe29b4641874904e2155c53a8db90ffa159418a85a9096a15a470583ff0efe36ac45585df11ee37fc4f58e150b6638c42da883f0fda171c04e8e2b10263a447568ebf04ee088c0b38a7c84ef08fc109816714f908fe20c8d13121a325c24684a11d7a15da106c0c508a61d1204ece2309ca227430c83f2808f217c42e886f14ee019c023827914ea3b1c15d8093021e059c53e404794ee0e3c76382bb01460a84172883704a20274088804d008e29d42618a71087e3b1c15d838f030e20a452f823d03ce29f2104c22d099a01220b3c4fd10a21b720aec54f0ba211820adcec702ea29f2078c86f1d8e0aec42f8a77071e217427e8922815729b43cc882b09ed028e53b827f0f62022441b40679d8e13f40338a6f10de3b1c53982bb10be29dc1c7885d12461eec0ae815b14d9019e078886f1d8e29cc42f8a7700ce229c43a885d10e6028c4288a7c81473b1c15d838f09fa248c08488d9012e025414c85ff0ef609641228a7d08ce1af406a843d11621f6c20583570156028c53a8305032220e411340f182ce092c0b382491d8e29cc15d80671152229c14c885f14ee217404b823f049a18240208209084e10ac2218a7d01e203543ed840b14ea0f84051871e84133b1c53e8175821213f442886bc82cf09244378ec714e60aec42f8a77071e2174537816702b629ca0b3ca6d02ba13f4491415d80ce229c45480970c12153c1dc83c914f5056e76382bb14ea127453e415184f20d620a5c03b02b5052653687a10f5103c615d877b10a217fa04cca6d09ee269453d406781e2019c04c824914de0ee443a82a310e60efc06e8941018a196442f8a7705ae2b440eb814914f60f24536822d109d05261dc8a6f0e1a29ea04cc06714de03c41dc8875054621cc1df80dd1282031432c885f14ee2cdc3dd859f05ae1d4c53d8751079229b404c8361030e07d4116827681333b1c07e8a6d079229ea033c0f10772096476382cb00cd023e04780790815019e763810910ea03c415183b910e60efc42f8a77166e019c06e86591282031404c83c914f502665368a7b0ea20dba033c85f14ee217443780f1077221d44398a7d166e10e4763885108ce043415183bf00ce195431e8a6d088a29ca033c3f71d8e2144233810d0122167c04b810904120dcc763885104b21dec033800506e60fdc763846710a2043443f80910b3e) (ReplayFast.packedGroup 6 0xfa42ac8a7905da139414c825d0f95048604585d9101a048453e41a394f6017c4ef808b11c200a42ec880d032a29c44b0897100a229d41c188e7070e0afc53e817d8c32185c35b84d5096e112c1a8828708ae1aec325877b0fca142202fca7112c225ec4b8805100520e0c47083870bb2022c406817d0342017c23186b714f9017e02f8849083a29e202fca7b1122191402f417d94ea29cc475838311ce0afc02c877b04b2212420e8a7880bf14240ee89ca80a324a453a8a73062a36e46d18819103600a447588e111ce0e1c1bf82bf0bb2020c0458095012602442c08bff182602143a4800b00be29f442885f11d8e29ec4d2805111b60f9c16486791a260ce45378c990cf629c46748915048611d4670877501b215ac2c885a509d626844b685a90efe36ac45585df0b56246409184dd02ee107453c417794e2090c53a847504d603640ca822703d208bc21f81ff05220222091ca710cf229bc1218bff193224546748d131de63a1c53d8a7514e60c546dc8da313e620d40d188891bee089c669838d1bfe08e41168419138a386c2fa8c830bb616cc34b8e31195a0bdc24c8e2d06861fb42e68e0b0681017e049809500be17c453e405f8bb2239c47088e311d600a440d8819012a024c045880d12c2048c53d861b0c3a24a453e817d0c0208d40e6818b1362083447388e111d6022c01485d9101a258453d8a7d057e0dfc471881b103224a430e861b070e0254049812302fa180430181cd08c6281c5078177046a062c0fe824914ee25ec23b8a7514e60ddc4e784dd051209ac4248259112219143bd8743053e01bc0f2822d12be20ec02f420d93e61e1441684f10f9212041768393057107de12e84e4839b08d453d812d0b6e1cac5428a79075a26c40fb84f10f9a1f1c28e849b0fcd062e50388b282fb17641bf838711ce238447188eb0052020c04a809301162ffc4068091182625840918df714ee3a1c53d89290242118c50381771d3e1604042800b141e334c66f85911402281c77986190c2e1cd44be8ec708ee1d244948a7514e60c546dc8da31032206c15f817d0b0202140058a0f19a6337c2c88ef312fa3b1c4b0897b0e9229d453983151b72368c40c881b136207f45378c990cf6245431987c10b4a12d42d4877f07fe37146ed818b14e60afc26e81cd145629e20e6ca7514e2090c06c847b03d2078c0f88283069e00fc1d2418b93e620b41ea8a711a26090c4b6838d138a1c2c70083e91c42388c1b58a7911ae1394077816e82fb1b5c11989b713e629bc64c867b105a0f5448a863314e2344c3e085a5048613ac4b6838d0b521dfc6d589c50e160ffc4558e0107d23884711855906d629e446b84e5020e0974038830a82ef176415f837f11ce23841c188eb00520254049808b101a25840918a7b12f611dc30d861d125229d45398377032a061c10b821f032227cc538806f00e216641e0804d061221244d881fd069e191424a829e82df192c14f412194f604b42db872b13ea29c43378195024226c40fb8a6f0f9a142406c82430c96078c22b82830a39048e53d8929141a04b453e85f10e5604840fb847f0f9a192c3cd41218c3618741d68a7880ff1a6434d85f480b7218c462405994fa055453d82cd14ed0156337817d167a27ca014ca7500521dec090825901260154537810700b209642be884880b301642bf884880b3016402b805b12520964537806111d60e0c473837714ee212409185ed06ba0d640e581cd08da01fc107815908ea29f20acc15f134222e2090c16f00aa29bc014877b04b2056453b8093020e025403088eb11c60e0c473837f06ee0afc53e80d5109229cc53a8121024615ec23a808f0bda06443d58a7b06ba0d641e789a5050e03142858a7902b61374283827b053214841b883aa82df246c53d415b85da134c14c8371061505662bf8848811329d41838aa1061100a602a838306fe0ddc0448a750afe01545378093012a23ac1c188e706fe00a453e408982b229dc537806111d6239c15f892900de01c41ac835f08c629cc53e8a7508ea0cdc18489fd0b6e27d4189808909ba29c40ca824301b228220acca7514ee0afc539815514f904660ee893880530afc149847506120bfc0148119125217c453d884b059a20d4538819514e6090c53c830d1501046615f86bb050e05ba02ac383057e29d408c8a7d00aa15fc0b386bb050e05ba02aca7d0232056453a8091012a018447588e30706239c1bf8377057e176453b8a7b1236269453981550ef60964424812102460fac1f985ed0bca0d740ad819114ea02440bb821300a905de3d5846d0f120d3c53883a50f76182a0b7ca7b134a28341b141678ef60964424415b818a02d41d7405580aa072a0aac2790d75046640d811910a229f2096c7a509cd04660ac8093012a0dfc096857f109209643bd81190be229f208cc0710afe21242c28a730cf220644948a7500c223ac47382bf07f604645068a7a823316dc4fa8a71032a053c0aa8a7b14c226943f1874f0d660c2417f829f06260c3426c822d087e0d8408c81d2825b19e449480910126025447588e311ce176453d89a50e9e26644d889b714fa17c409681210246056c1f9412d86ee0e0c030815914f6269440c89290122238c1bf82bf0bb2212412c86450ef601bc038835905fe118c0208a6103ba04b415b87e682b7))) (q (ReplayFast.packedGroup 6 0x83640989e31c59039e2cf80e68417246c245420990be246c4ba420194da18c427b405589aa01520feca6f08ce1c4a0f2c5fd03c300d453941cd91e615fc543405b85b2016a0e4c55707fa29b20a3c4dd14f904c60a381310a59030e53b80c301c20d5442f85168353106414a8a70834f038c06180e10a3d068e53982b51211067e15e8cab010a0a146428c83159632b201ec03d14dd05f642d86f48147028c539417785fa127a0b3c2fd0f2d056e5358a76823b1c5c08e40678f32019a0aac92114f505462dd831a829f0ad451f414381c61f7209fc9fb166e27d209cc3f704c104ae3d2880482471dac105412187960b0a006c00d0351027604e8e2081ff232433d401b8036005c04340bb80420074043406d94de03bc38a405f8c361e52018ca7d14e600c402f8a7b005229b4116809514ea246c475838311ce0afc0aa81670ef6064449580b514e214342db80611131017e6fa8a7700523214142808517fe0b6443c8ce100da334c31980311de6002c2c88a6d11d60e0c47088e7070e0afc40d881914e6368c53a8db90b4a0c542d483ff14f60b3448d8663106a28340ca83d514e233a468987fd0832024411684eb12da304c40387390efe36ac3a4838d14de325c45585df138a23dc6ff85db10d2386c71883430b660d1474387ed0176017c14382750152292420a814f12de149476381e10b9a25dc24c83411142154205dc02914da024c3bd80fb016a1ef453c406d806203fc01880bb01661c6c0368a7a81ff23ac473881b1032222415189f5141e29ea036ca0f12360e9a018c02914da0ddc539806d006201842be857f024629dc0c9812a806329f4018838302ce29d415f86bb14e609e453b8a7114f62834424891f0fa629e2036ca7514e60e0c47088e7057e048442482590ef603fc35d8a7c806329d41bb8a7d02a20a1c1c18387034229f435b846300c229d45398819012200a453688eb11c62384473837f06ee0afc2ec822d046e24ac25b877b14f629dc09c855b082a01b413a891b0afe1144441884914de03740188a75110629bc0d08a7d14f6246c35b84b714ee12a423184d514e6206440d82bf018a06ec16888d5046207844b089a3133e050c09f847102b6092411e866d0e3e094c1d280410659056e0f381e90506036c1f9850f0dae279c1fa414383c208c45378a7905fe026420288bb0082256406d86f9034e1f0c3b4403183a607c421f834f0062050c184415182460b0c0b34143910e0b7a09fc3bf128104ae1168279096e179c3bd412380c215fc4d440ff81fe29ea090c1210b3629e2090c38311ce176414489e714ea29cc049802914da238c47082bf14f604843bd80fb14fa14343538a708243067c07fc28704f229dc2258a0c81fb08bc09f40a9850e09e40548a7681d31e6433a407f82a229da02fc6bb14f901661b48680805329f447388e10052014453d805914ea29cc1c182bf00be0e0c47382bf02aa0ce40b3405f94ee283422582870d76059c19c405994e2239c47088eb0052206c40c80510122304c02f8a7514e6238c1c1838706fe0ddc15f85d914f6269448d8121011620343a486170c3a186404a8093030e016444483d500fe236c09580e914f6246c4d288db1032206c1ea8a71101a29d453982bf00ce050c08480fd0c3a29ec53a8a73141a281c50089cf14ee29f4004815507ba14e430340fd94ce03fa074c0fd08c628345038a01139e29dc004818b07ba048c4a580e90a4d048e22b825d0c960a7c22280a3041103f640686190c2e29ec48d89a514ea29cc4fe81230126185c53d80fd021e05f41a884570d6605ba091c12308ca29f2091c18714f6246c4d28a7514e610ec222843d0886056c53d891b134a29cc57f893d04a60d440ee80c5024605f43bd415b8bea161c11c82530b720d440ee8249047a091c062869f0a660104181871f040212f40e8412b94f60afc47388e111c623ac014881b103229d4028805f14e2246c4d285d9070e0244609812106ee0dfc1c18a7301161d2440686170c32016403f88db07aa061c30f8a6f048611bc39d810907be10ec114822f087a03fc50689cf14ee29f4127817702aa133c3bd816715121d7c3d5812b06ca056a0bec9b314f9048e3de8a7881ff29c41ea89fd0cde05dc53e407f94ea29cc18a8db919d209a42c08085001629c453d84190b3a368c1ea8d13124a16a44448cd319be33d468584eb0efe37146ed85ab17fe246c4d2898f01fe19e403f8ec714de326433d89150ffa0e344b6870b1232048c33789cf0a1229f428c80d908ea103202cc02911d6239c0288a7514e60e0c15f80590ef60964424841d14f104865388a7b057e239c470802914ea014448d89a507060e1c2ec808b0342203409084630d6e29f2090c1a114f605f453e405f92e2014453a8a73103200a447588e30706238447382bf0bb2017c19c882d01162124406825904e61dec22b805914fa1ac419b81c880bf25f4763896112e211dc0288a7514e60c546dc8da31032206c01488eb11c60e0c47088e7070e0dfc15f85d914e233a402f888907aa334c68984190b1a020c04580910b3a16045ff880d1826249404287490c2e18642d48cdf19ea342c275877f1b8a376c2d581a31de604844e78a7b0e6a20d453e8e9f14ee37dc0aa877b02ce24ac0958c8304e2155c3fe838d12da27143858e011d0e) (q (ReplayFast.packedGroup 6 0x3a1c53d82250bae0e5c5388ce903de1ff425a8323011a1e143c086390766046c39a8da314ea026c539877f07fe0e3c15b80350606382c17188f71c320d342d98e2112b502360388a5114f60e5c15f892913e6051c10e822100ca29c406c82bd19a616340458bff05b216040428cdf0b22304c3a4826f01fe18cc67487fd096a0c8c10a802303a207bc20c81cb00c2012c53b8e9f004a21447638e3700e22944779892914f6088c2eb8a731b460e3c3bf8123134a1a0c1de831b0a7e00d40ac808d00ea0b8a091cda314e637dc743880700a6159404e83910ad2382c23540bd94c6087a037cb3704420af410a802303a201942eb8a7300a229c43d9859f0b461c84297811500a6048a028ca7714e60e3c1108215057a008c0e5806103a2012c04581ef00a229d415b895f05c60a84536405181160194037827f0ef6094412c805314960ee2012c07114a2019415e892914f6088c11085d7042a21bc4838a73070a0dfc012807114a229ec3a68a71120e21bc03289290446088410e85d711e6238453b805108c617b411a89fd0f0a051c53e885101b226440f182df0c550146479802314ee01c45398a5114f61d3453882bd044208540e881ef00a20adc53a405180e2294453d874d14e20af4110821511e6008c0e881ef092e29dc1bb838514e601940288a5114f623844ca885114f9014653680530149009647780511032206c00e8a7507aa2a14433846314fa008c025802508ea087a052c7e912bd0076010801d14da02f42f7814080e3025404985f114f9015e2c2828c80a705040b48a6c809f1be42a28244805f151437c4023812a024c01185f114f9008e03880570ef601bc0008093004629dc04a833300ca0af449482250446088410e85d7042a29f4428802f0f021e645368a51027e118c53b80a514e900be0628a7714f629d4182847514e60e3c3aa8829009e29440628463037608d40f9813f04c221d41ea8a7100fe02f4017404f809e014c53689a50d06168c1f384f7053e29c401a86c501b20b8c1788156814b29cc1c7804f00a729cc05e89cc805f20dc53b8a7312be0d3c01782b70622014c08884c304c6029203fca6d134a14f41004071812229540328929043a09d4437807108c60c2a038ca7714aa175c4838a7304ea21bc1c7805700ca24a4110821d070a0e0c1bf877b000201c403f81b90cee228c3c2878b0e4e1ca41ea8849149a1834020855311f60baa185c1bb03e50bae23b899084eb025404985f114f9083e02e825082bb0c3413a4083803e2402032ca7314f629bc3da85d701060244063822514fa21445288929099208541108e87057a025404985f101162ffc107885d10be29dc1c7838907ee18e439a8b3710e61d24609805b19a60b6464b8581194203fc66d8563033e337c3198ef31d3e088c6d1815d016e096439383fb0ef623a4536806f00ca013c4af834f14e905765378a510992217442f8a77071e0e241fb8df71d8e38dc2c68c97033e337c2c88a7507720c542a7815d1b72382c1ab889d1c460baa107ccd30b1a325c0cf8cdf0b220b642c08ca101fe18cc3a48c1300b61f0425a832314a229bc7798ec70f6a031c71b8e9f14fa0e5c5388ce9083215942b4878f14ea150c6dc8dc50b4e1c3c2d58a731b4636ac2ef891913d616cc2da83090cbe1fb441f8e2f098237dc10743099d66254c39a83ef07e20c4c19f8308860f38dc70582fd94ea0c541ff8db91d3e131c2ef82551bfe1a8c489408394fa020c4288ec681070af4669858d192e067c66f85910106160465080ff0c66368c2d28db914e629d418a85a914a629ec185874d14e233a43fe84b50efe37146ed85ab08323bcc70589070e9229bc3da8e9f14fa24a47438225044208742eb821501160244428838506fe2ffc60980c70c720bf402d87350d1a29b42b283070ad236ac2ef89191c3216cc19c87270e5205f44248a771bee264c29b8dff10fe385447c84cd05ee02742aa433994e229d443789f310ce04fc02a8a2714ee118c0c5847b056e28a431d430b94fa0f341e5877a860f26c44cf88da813729d46dc809b0b510c0e53a8db90136282a17eca5300a22652172c61d11fe183a15ec2bd0e2d0b7e02084770da6055a16dc64f0d690b462b384190ad10b0e6dc8a75062a1604042800b04de03fc67085910b4a16a41ff86830d1a29b464289bf14de32640b6856b0ace12d43bf8dc51bb623dc4898dff0bbe36ac20c8568857b2944049809514f6091c2f88a7c8573225c71142b7861a0c4c02442a382da0b3a039c6831089008e03980230475018e47e84b90ec50176031805d02c10a8601a83bc852b222c440414b94de05a40a5428d8c2e23044f0413b918629ca040c5d714aa216c14640378a7a00d409d402d90be29441ea8a850546166c0404025804a0e9401b802c851b23cc483803111dd053e3468a6f029e1a0c5364289850e13a213ecc9914de2ffc3a4891484eb09fc171427390be29e20b0ca6f02be2a840b042718d52199404342618e42202a123c91b048d095627280030139033e0ac80cf04a1093e5368a7b0c9e269411f82c91271091e507813e847f29ec327823d934a077211ac7910f1604fa119ca7914e20efc51587f08463118c50686b7066229da10fc71d04a100ae015814f14d9084e53c867705d90846124824314ca1822107cdff1225) (ReplayFast.packedGroup 6 0x14653d805100e629dc0518a0c80e7014453b885e80e301c4537405194ea1c840288221004628ac1d180db0f66088c528807314da19a453e8023012a1dec02f8a72813f1d54539405194ea08841128a7b004629f43908a2b013e024c04a85a314da24ac028823a8147294451b409f94a621bc3a68231038d026e2cf89070725023606280b509ed00960128a710b3e1ecc515817b0e41020e05a81d080f329bc06a807188ea055a032c4c10ce1018653781470cee01840f140539236082414a8a7702e223a40244035898620ea012ca7d006a29ec1118a511236009453d891b14a229d453982b314fa008c112822304420874029811d141e1c5c1238a6f0f6e11d406c806510de217c42e8a770d6e1d5418284a7095a01c2029c03514a229d453983151b46022c5ff82d90b020214005809118261d2413780ff19c2164404a8a7d1d8e36e453d86a300463a1c1128223044208742eb8cd3125618cc3bd85a50b52014c02f8a771bea217c33183ff19d201e43fe88e480f33bcc53b8df50982020447b8e9f1c6e16bc2da865f0fda20fc7178e0b1c31009653689a50d061e64325853f004a13ec37f871480e30e7c248406594de283c357881f0cee2914030c0450851017e19982b080a70a4c000892b14f6246c52882b304620cf419b81210f8a29dc143885f030a1b1c3ea887f134a268c4cf80530f0a1e2c1ea805f14ae04f4539405f94de153c196863b0c361fca029c8bf0412220c51388a5113e28bc537405194e60acc1c7833304f217fc3aa82e912bd00de0698624806b29d40118a7b044a088c10e803514e60ad40a7843b0632111453680250f32192c27d86ff03fa29f201ac46514f900960748a6c804702445288a7b006e008c4ca885114f9008e01b8035004a0af4669808b17fe0b642c0808519be304c3a4826f01fe18cc0388a511de616342c8806512523a1c53d8225044608742eb88070f8212d41918a73003a368c3bf80230f0a1e2c390872714e233a420c85650ad236ac6e388ab0b4e29f442880d91d8e264c4c889a3133e0b7c31d861b0c3a17ac1d6826d077220d46fb88f7060d008e15e8cd301162ffc16c8581010a337c609874904de03fc31988070f8212d46d1877f00ca29cc00e858d0b220c8c536816d190a00dc0128035073238dc0388a51125229ec1108215027e118c506802300a6012c04e839104a2382c028885114f9014653d892914a204fc5068df714ee368c7798e871d8e0144528868d0992026c4dd8a7480a332641678e9f08d500de53985d7043a08841118a7b12520af40328071006e29f40468023004a00d40458e87044a08546d18929011a37dc53b8ec7057e0e6471b8cd317fe0b642c0808519be304c3a4826f01fe18cc7798e9f00a21e143c587810e4229c4674841901b21ff453a8db9096a0c54705877f1b8a376c47b8e1900be29d418a858d17fe0b642c0808519be1644609874904de03fc31985a51b7216a41ff84b50efe37146ed88f70b6616d47638a51125226941f382df0c76186430b85eb0612244c32f8dff0fda177c41f8dab1c5e15a47108e2309ca1594466864b00c209f202fc01d00a6020c02f405199a616345ff82d90b02021466f859118261d2413780ff0c66368c2d282bf1c6e2944779813f08c6012c0e88a751b720c542d48e0b00a21f0425a877f1b8a376c47b805f0b4629c4674841903de159450c82fc80c31acc35a405f94da0074029834f01490146609827d0636201a01bc85114f900d601a885114f900d653e80711252294401a8463027e00dc53a82bf14e61c8453887810f0a019415e8a7b0446088410e85d7042a036423a808d14ee008c55284c3071e074c0f881ef069e01bc1fb8379073e0e740f6805114e6001403c80a30502027c22680410e2a24f40974051887e00ec0b9403780e224a4528803508c604fc3908a7114e61c9c3c2823500ca29ec111821d0bae085404d803710a229f201bc9931322268c4cf8a7d01b20b7c31d861b0c3a0eb44fe885f0772008c01b826c806b00d40388a5100ca24a453d8223044208742eb8a7d10a20144011885f141a0e5c1668835046a29c43c281471442289c4c8899301b2078c4d1899f05be0a0c5124051857a01945398a7b006a24a40388a51004a29f44288917003a3b1c6d18e3719a6022c5ff82d90b02021466f8c130e9209bc07f86331de63a1c11085d7042a012c0e5805300c20e44128800500a21e1c3c587830d261a5411a85f90772283422b8e9f072e37dc3148ce90585014615e806514e629ec01a892900e2294453e8851122e007410a82210096014c12880050116175c0e5806100be29b4111809b132604ec4d1899f08b6187422b85f5075a1df43c0847313e618a402889c0813724a4215890e806b29f40388065125229ec1118221043a175c4288035011b0afc528885f141a0e5c1668835046a07cc5388785028e288451381f101b207bc0f18a7305060b9403783f70786183c16f861b133501be53a834f08ea02f201ac2bf004a01c45288065057a29ec1128221042a29dc011804b03a200d41fb8a7508ea29cc3aa8335072e29c40f782b7017900d615f806f0442085415e8023039601840e8804b1bee29dc74f802510a23b1c15f8e3719a6022c5ff82d90b02021466f8c130e9209bc07f863300e22944779858d0b22))))) (q (q (q (ReplayFast.packedGroup 6 0x7a44ff42fd94e2339c388867c857b325c5378c1317fe1d242af82bc85e329c46748419138d0a361468e9085d733c4174c41911790b66669826885a313442658a88859f042435e42c394fa144457a840a82bb057453942bf8e92087215ecc1309da0a8215cceb312aa3ad209dc44502750ade539831514e90ac61928a72854b0a8c11e40ed842203b464241fb992e07ea128c251054736e46e0421385022b9418041eb887e07ac1418212854326b436d8214804f29bc0848715004e214a14bc9330b71084610889bd104a17a405242958e0a0a32056c08d015909a64ec88bd04461064134428d90260954715427f98261d242af427d8ae21c0c10e427581de287a138c3c70526174a04cca7d08ca0262137c907007d09b6110877484d7148c46788cb04a509a66738570839b07344de88250bd228520fdc1fb194220940768c85142905ce10a89ad190a137c0b98c8281d3163407441fd843e08842c881f703f9098e10f82210b221dd40fe426183f609ba128cddd11ed092e6ee8918847b37742d542359bb6246205ec78f017908c63c78dc6844b1dfc05e42239a1225b20cfc19f19bd002e0cf800a810b021466f4221810a338210fc085001507260e48562843b07242b2421583923372108c2d90ac1080616c8580839b09a42b0417781c2080202ec05d048901160228a6e80bf05dc1684015802a017a082c5cf039901ee03d8a70816304140584181830229e20b8c19302e100e632380388137026c53c420f937629ca104c24b042104fe435813e825b269c52188f50259080635986490d6903a62c880e883fb13ac15240e981d20a920fdc2690b0101565388ce9083201520fbca7119ce131402a40638d22006c44a806283e31d6402b41e990be29e20e9c4a51389074625d8a3107d9072e4208254838f12842468ebc8377178c1fc41b989b609aa064c79f000d01ee53782430342042403d40b1816203241e885128303167c48382ec82f73acc75a89570fae32ac656801b005a254c53686f702e705b45374171832a061c36c8a7082d306040cd847e82cb12dc0b1c4f5078a128a0a8c92d1b7215b20a7c47104d504be482801b112a260a089c12f022618420a0ca710f76196416b401394fa0a4c4414011802600443bd413f8e4a1f3a09ec43114f104ee15d84f5087504ce51583bf13e504be2fb85fa80f729bc5388a7d08ce01ea091c2ef09fe0bea08dc76703ea29c207fca6d134a0a7a078cdb914ea02f42d489510efd02a60548a7a81db29bc64b84df010103a631984ea804729bc077802281cf29c40c381f503d1036e1a881330d65016e02d856481a7170453d40d183ee027203dca6f14fa0e6c1bd807b0089033e15c8e20819b0f3407640bd8b4e36e46e240a585b21572051c1fb12d9027e42d8596810332844de407f91e6170c3c94073832a1c84113407194f619340d287730ede1da4284406181721eec23c890701cd01763f787df0a51015667a8d0a80a70f6c12940518f760a5a024c00514f100e6062884d01e100b644a8270804b32645378a6d190a0a8a011c0cd02ca0582002c05114e2034c53e80d9004629ec112822304420874528891b14ea11d4002878b0d261a54341868d077229b4030805c800b29f40698a7508ea024c04a809114a2014453880d9004a008c53d8223044208742eb82150a8600143da811d005a00e404880050bae08741108a7b004600940288a7d005a1ed453a891b01a629c4111878101a21e2405e86a7006e14e201cc84514da14dc31782930a0e014c01d816902c500de36186f8800b29d453d805514a2150c53e80d308ea246c0288a7101b208941118221043a08544d0800507ee00dc1fb8a7508ea008400f821f14e500de02280390e2e10fc33b803710be217404f8a76806f27f441a846314ee036c0244005843a088c0288a7101a629f406c8a7500e211d44d08a7b14a2150c048891b004a008c11282210bae0854002878500720a44283820900ba29dc42e8171006e1dea002c041007e1be4141800503d500e623a8a7101b226840228247027e118c0f5843f0072083c0e8404594e203644d08779148a0114067405d93e608c44ff405580460244045808114ee29cc4838a7b1236014453880d314fa03640128223044208742eb8a75014a1e243e880550f0a1e2c05182df0d4e1be429c80050d8a235a02ac05114e229f41118221004629cc045808114ee29d4052878901a611d41bf838510de294406c8a7b043a015403981e303d2268402e8045043d00de439887504b217cc3e880370772031403f40db80ba0742069ca7d14de175c04887b5018e0144012802314f6088c110821d005a034c53a8a7b14de175c048805114e20884011821d004a00b448d8223017a029453940d38df2094c53a804104b60cfc2a183a501a61eac1a78a7281a729d40528a72817b1a3453d878901ae1f4433480bd018a1d6c53689db139e2694046853d0eee1f7c3f7876d0a1503460528a72817b29ec3c480d70cd2031411e8a6c814b025402f877a805b1ed40638a7114ee217c50683550ce61b1c37c825314e61f8453a80410a9e096c19f805705660e9401681f5069e135406881e8814729541128223011600c41c28991133a21fc36e40738446008c52a815114da014453886a701160e0c1c2877b01021aec53b827914e5) (q (ReplayFast.packedGroup 6 0x37fc70582b70596385401081ca870f16b41c34285874216b43338e1505ee1d7418c821f9d220a141ec80e51d3e087a15bcdb91c1629e4482841d056d01967058a79046a019219ace23013a095444e8a3902950ae66fb8e0b14f20ae47598eb50d461c1419a445b873a02220f6c22f03d9114e59e89f8858b0cbc16242b7889e253c15b436f9c2a0d96225819f0b6a20fc48585c9051a0d9219cce91051a3a9c05b812306de02ca056c4fd00ce2144056877a8597067c70a82ca860f272419c8501060d028e6748bff18260854051443b842a33c20ecc8df1b56076219ac2b704aa26d46ff86671c2a20fc1a283e6823f090c1138851023d0b2e41f8334823f119c093811f08760f3c16544519a26059c13a8c82889f3a1c53d8e01033e385441f8335102a21b4106444d941e20c4439875083b3370415c41bf83b206fc20b4163894e132c0b1400d818a0032051ccf10145034e12c80d30ef60a1c090420d8bb608320cfc701033d112e70581888237046c34340078dda001a012cc85042a334c17480248893241c31c443f9906334c10e8091182504be6698c8319ce08745388a6d025e0c8221cc0410df110c65ff8c1304fe09f2217ca71083233a46698bff182608744dc81ea885316ec3cc894483d726d415b41c1853207aa0d7c1c1035e16e20edcbff0851075e0eb81db109d10b633383d088531d240e441ed83da26ac41c43b389de0eca213c017003201ba0f5c1eb14e10c9653880d904861354502422984520c921e8c501149e0f420bcc86f145605e2210ce37102909a60a08a70838f368c0e341c999a6320c1088cdb14da072417988bd0956334c13488bd03520a8a15cc40f0571007e6098db912d2007a20ec22312c910564a28252841f29d403b8887041d0d7e2608e9f1c6e0c5411a85af0b6a17141af4413810a05da1afc0e505f6382c1af44119b5a08c4152840f0bbe29ca207c24b00cb06241a183c100ca199a206c3550849007e5ff801e8817253418543fb85ea176a192c22f0e3d05063918140803f334c4a7801f064a1cc41fd44058e6222f2201c1d113890fc65ff83f087d72ffc60983ea87fb024413f43fb8e920bd21fcc239109d09fe5ff827e87eb113c12943f198261d2402d43ef898220543fb43e98d660ef21f2c3e907c90fb6748828507b2039417787370165032e25b84d50662032a1f2cc9707ca29ba18ece93063902ae75f80aa87d71d2417a431d9d3e17247538ec1016e0bec18e80b2857f29c420c8ce919a62ffc15f890487cb25a41f2890487d306a448243e7902a0f9a0e5c1cb10290f9e74383359d220a141ec828d06690f862728063077b192c07f42d1836a0a3a0b2c2d102c90d3627280d108fa2192183c2d506990ba61de82e9060e1b6c0e443df934a19e44cc43d99d3e17221a0ca7d1d3e106c1a043a7816e3aec1d343d587ba03fa174c2e907790f4671b8342875f20fc1d743c19c16062470a819f06850ef66738cf114e222f4516826881db080407643b394fa3a7c20d8350875f242c196c8151d7e3a4475380aa843f3a9c17d8ec1065902ae10f80aa87571bac7488ea71d8202dc17d80b309663aec18587fb072106e61cf84f303710e9e25980b302450026513800887470c64195801b01390e6e25980b2872f293c43788b4871b0a1c53d864f141e11221c3ce15064e288c17b834086cb03941b24385849200fa0e3ce91038e002a040c08104210e06763857286f721f43d687bf15150dde53d891d0b150dce4a980d1116d0dbe2598ebb06161a8c22f40599c420164711436d902e092a1b4c8490b410a3674f8a7d1d7e3b047598eb50d463a9c210828c86a317141a8434d81ca0d321b2c32d05f50d862d78327068509860c4858f05ee1d741a040818e0602020e6c1cd0e06098219cc5c906710cd6072833486af199c1ab435f8cc202ca1abc5c5107e0d46072890b069b0bec75f832c8697199c1a1c5b5107e0d062e2890b0673039475f833585de0cb62b980b2865712647168340863338ac2a8430b8bc23af216ac7a70b8d0a163d38eac843f1fb42e3419f9c3638c20c4ce190b6105de10f859081cb3bcc2ea40b79de615e2059cef30a99002e1a5819f050a3284052882519b6102427588df14223864717883f0fda3aac67888bd1b5637044da8dff1c2a38ac4098e911d4e3b0425983f9001616442d2822507fe16b42da85c9080202cc1ec8f1e81670b54280832a815b0624056406181ca05da00ac0b3016e0182007c00f002909c65078a7a832f09c453e40b1832e02c20e4c1c9042b084410a426184c226f2184c3ff0b5d004e53e83cb00250ae615b89b480c7139437d806284bf204415c825f08350c0e53e85f1002608ea153c81105720a9c18442d38402328418c855f06060b4a151c6a9112a0c2a125c2a304950ac640882b91515008667f811b19f9007e010801f05610c9600b801905610c6e6d181e486332964108430b90b2021a184ceb31d6a204439a89550c4104ee36486d3133103ce079813a860f2764174415199d205445384303842a1c0c4d642eb809a0d3a169ccf105d10b1e16382d2854326d4125406380c613920f2cdab04a105464d682ea819f12c40a840638dfa033a019c03303c9017e031805e84a308c4128406380c622f2133ca71087e099a0fdcc9714de07ec2af82a08603) (ReplayFast.packedGroup 6 0x304c3a481cd19a6336c5378d13193209fc1ec801f025e1c2c6ff8a7314ea00ec7058e151b720804110863309d60c6c0cf831501d216a41ff844b1c6e20fc1a28a7914f63a7c743890b0b922714106858f0672000c1d5403f9d8e0d94743403b9d0e29e4483886f0b7a29c4515800714f60e1c41688ef11e2007c5368a6f123637dc5ff8c130e9207346698cdb1a26326413f83d9025e1c2c6ff89c50bb61c94391872b140e28046d18db90402088431984eb0636067c641859f19ce29cc53a831501d216a41ff844b05663a7c17b803b14e629d41598d131bee29cc53a83151b722ffc6098749039a08041108cd301d216a41ff8a770c6613ac66d8a6f193209fc1ec831b08960bdc2de8a79120e21bc2cf8a2b14f63a7c70581790302163c14c875d1216005c00c80ab1d4e3a4418c8e210ab202741b5808710820caa01dcec706d202e402e8e0b03020064130858f053213bc279837d0eba02241838311061a0c5c016832a80332044351837a802f29d400b80190076223a00fc00719a6339c2298a7914e2167c5158df71b72344c5ff820118261d240e682210c6613ac66d8a6f193209fc1ec831b14ea29f423a8a73062a03a42d483ff14f60acc74f822d02da03bc2368ec71d0e01c443789070b7a007c53d89a514e629f453c891b14de11b4077822d14e2167c515886f120e16f41c381950e461c9441685b906d2108c124869d10fa0bb40bf81ad0a15007e1c38da312ca32140ca8dff003e16e40cf85db04920454224803f0e6a382c0c0826105320df417f407194ea382c71b844b056637dc6898e9f14fa0dbc2da8dff0e16241467e8cff004212ac42081a90406249c0378255073e0e74333883f07660d0a003ca7b14f201f408f8bff0e92304c64282151a2608040e68221081213ac6fb8177064603c41ff88ed1d3e091c38881f90636001c08f8a7914da04a45398a7514fa13f415a83c701f1001e76389651bfe04b412387191236283c12b886f120e16f439588490012288423488ef133e268c47883ad0dae1e743d7863b018e11242a7805d04a601c4003412d9c6e382c1b78e86825329c4515820b14f5047e03e8bff0402304c3a481cd044205dc6fb8d1309be047c64b81fb081213ac19180f107fe04a40b38a7b1bee2ffc1008c130e920734110811f03f610240bb8d1309d60c8c07883ff14ee01f464b827f025a29e4515820b14f504b60fc831b14e60e3453c8a75071e3a7c53e8137048e1c644d2891b141e19e43d0825714e621bc48385bd10920e5c096800911de11a451088f1088a068c09a41379c6e382c09b8ec712ca37fc1b78e8682cf320c0b3831b089629ec5ff84df1906059c33c8a7714e60e343d08a7505660e3c6fb8a791d3e29f4507891b048e209c0a484890e221c64444896507720784415834d19d237fc3a382e3094a067c18989c512a6176c511834502ba3b1c2118307103210820aec2b3071e057432789a514fa10ac156823f095e18b412d89d104f504de27e8851056904d61ee82da825329e45388a2b041629ea08fc07d14ea29dc53d8679071a1e8453c8257141e246c12389a50c9e1c6408f8a7305660e3c0778459026a04dc16e411f904e03fc12286c5077606dc401407d94e629d41598bff0402304c3a481cd044205dc53b838f1bee344c53c8e9f14fa29bc64c847504fe05cc20484eb064603c41ff81af14e2090c06c81c100fa29ec53e8a7714ea06bc5388a7903820e3453781c31d8e04a47058e371bee2ffc1008c130e9207341108c9904fe05cc20481771a2613ac19180f107fe33a4169831b1d3e37dc74381c480fb29b41d3845f01de01b4011870b063616e409381251bfe09c453d8e87123601f471b8e0b06de3b1c27e811e80fb29c44378747140a01f20e2c6ad06dd070e53784fd058a1cec3bd81c5080d07060ca824714f504a60d78a7d14f229ec2de890710de29c412b8a0f1236091c4fe812d0e8e1c645138a21109223bc4788128835f29e4515820b14f5055e6898bff18261d240e68cd319b633a46788a71083222f46d58201044218cc27581e509fa29ec53c8e9f04ea019c2df8c8309122194743842f04ee13942da8dff01c6199c70a8735075d023e538818709fa024c53e8851012a243406c82430212119c15d8a77071e21bc1c181570ef6181c3d581c3035e06d41ae808f14d2079a0abca7101b217fc3e281c0825329c453780d904861e84123864f134a06540ef810b0b72078c38a8157050604a421a80410a0617ac30841cd839a03b20a6c0ef045a0a5c0a689ae843308a414b40db8dd209cc3278a130b121184155866b1482291c06d82190a8d0ad615a836683f333a46788a7102a222f4239801b0cfe07e20e9c17b03a503e607c877a88e7334c3a48c1317fe0ba40ed445f9a26117a238c6e70a820b6a237c7491826344c64c8a6f17fe3acc75a817b12ae074414d8c83120a09d4673845288db0aec222817488a329bc1008c99010205cc68984510ffd11ae342882688c3246c139860488bf09d43ff43ed907e0d141f68e868783112c2da83c1059638541c8855910290e9e5368a6f02da32646428d1304ea260216ac2d5074d06765688653033911766e082b887cb0f9410ecbff18261d2410e4453993229bc3a4843087b30b640b681c8870f114c4f942b79c160e1a0e5ce87083a))) (q (ReplayFast.packedGroup 6 0x8344e4831d1b460a2a021ca6d0cf2246c02183f711fe244446c80930ef6217408785b7051e280450380c507a9010e53683c90b3e1eec51589a50cf2246c00486230a92153c1dc81330b6e0e1c358839309a6281c39981bd077626c41eb818b01fe03243258052803729cc53a800f1c1638dc0018df7062a36e45ff8c130e92073410082211a26001c66980e90b520ffc31984eb19b629ec53c8e9f14e2339c00d8ec70086006c7638a7314ea003c7058e371bee0c546dc8bff18261d240e682010442344c0038cd301d216a41ff863309d629ec53c8e9f1b46237c50880591bee29cc53a83151b722ffc6098749039a08041108d13000e334c07485a907fe18cc2758a7b14f2006c6d188df14223b1c66d8ce719e2003c7058e371d3e0174003822d14e629d418a8df71b72344c5ff820118261d240e6822119a618cc2758a7114f6000c53c801b1b46237c508891b07be269433c8ec719b6339c67887bb14ee003c7058e3701d216a41ff82b3071e3a7c53e80ef02761b3c31182d71d0e0fdc0ca836f084e16e46ff815312ca083c202405d87e210746ff836f1d0d01660e48028808729b464288ed043a11cc18d804300e23a1a021c3e50e1637fc1b78e86805325946ff836f1d0d006e0018a710f7629e45398a7514ee003c7058e371bee0c546dc8bff18261d240e682010442344c0038cd301d216a41ff863309d629ec48d82b3071e3a7c53e801b14da072433c831b089600a46fb8a7314ea0c546dc8bff18261d240e682010442344c0038cd301d216a41ff863309d629f40078a7914e2006c0e4831b0896339c21f80030f76382c71b8a7b05663a7c74385b500e2011c4b28dff033e385441f890b0b920a3405b8123016612cc02183f7084e16fc063837280871eec53986230d62152414c801706e500a664b812f0e1637fc0cf8e15107e0d1401483f711fe244446c85bf10ba031c2db8e871402281c48583dd01fe192c49784e51d6a0cb2014ca6d134a19e4538859f0f7628ac0a0891b0c4615242a783b902661ac41c984d3037a0eec1eb86cd01fe04c41f1401b89fa214415a400f800637dc5398a75062a36e45ff8c130e92073410082211a26001c66980e90b520ffc31984eb14f6246c66d8a791b46237c508844b003610640078ec7007e325c13f847312ca37fc0cf804319d20fc402e8a79000e29ec001800f008633a45398a75062a37dc6dc8d1317fe08046098749039a0884669863309d6368c46f8a1114ee336c48d801b007e325c13f847312ca37fc0cf8ec7083203a42d483ff0896234402c8a7b0006246c00786790052108a02ccc851c16385415f89c50b1e1d741a283a300b101764828a6d1906271426f85db09321d741a28e0b06560166743821e8087241c00485bd10de246c3dd859f002a16dc099860f05ca280405f88190c361da440e403f920e09d45368679134a0f7c211813b0d8a1b4407f83c30c8a166c424400f800e29d453d8003003610640c38df714e60c546dc8bff18261d240e682010442344c66980e90b520ffc53b863309d629e46d188df1422112c66d8e9f14fa382c01f84fd030e246c23680950e7621445368239012600a44d2800f0cf20eec30386c50a7100fe64b827f08e625946ff819f1c2a007c07c8a6d1906137c33c8321138a163c3ae8345007633a419589c9063a0ca47108e2311a6233435980ff018a192c12a84e503de0fe4244403b94da19e42de890710de28ac3dd809b018e11241f48144803f09e4162401b94f2241c00485bd10de246c53e8a7314e2050451587bb0b3e00542db83870c1e0b945008725105a186c02e88ef0ed2115c1e98469127a13f442882b4800737dc5398a75062a36e45ff8c130e92073410082211a26001c66980e90b520ffc31984eb19b629ec53c8e9f14de326413f83d90636112c00182751d0e320c00f8e370b6a382c00d8a7314ea29dc00f8e0b1bee0c546dc8bff18261d240e682010442344c0038cd301d216a41ff863309d6336c5378c9904fe0f6418d844b14fa000c7438e370b6a29ec13a82430ca611d40dc80d9030e246c159838f14f213f4084885301fa1cec42885bf127601040498175001e00f4303843d00b21eac0da86670cee20fc01d885d008e0c141a0403b83e60e1c5008a07007e3a7c4858df714e629d418a8db917fe304c3a481cd0402088466980e90b520ffc31984eb0636112c2da8c8314da29ec53c859f0e7a188c172861312220a9c40780ab06423a9c38589c500763a4201fc1ed10460c3c1ce8283084a01bc1b880430761006e76380710976006c05d817b013a0d5a01dcdff0419007e5378007000609d46418a6d14e629f453a8e8701b210646fb83151b722ffc6098749039a08041108d1319a603a42d483ff0c6613ac66d8c9904fe0f6418d844b14f629e46d189651bfe067c17b803b14f2241c4378a7514fa29bc23a8a7b14e6214c0138041003e023a01dcec71c16385401d890710de2694121891b14560e1c39e882d0c46042c16f887a807733a42298905138a163c3ae821f06320cac7108e23112a1aa409e401f8c4628ac39e8386800737dc5398a75062a36e45ff8c130e92073410082211a26001c66980e90b520ffc31984eb19b629bc64c827f07b20c6c53d8a791d3e007c097870b1bfe00ec71b8e0b1c2a00fc6fb8bff000e) (q (ReplayFast.packedGroup 6 0x8040fe85a907fe08840fb84eb0006293c1c782b314f2283c418885d11b20fdc04b85011c16011c71b8b3f0b3e1c445158a7d14de326423a80ef02da09fc228831b0312008c19a8667107e0d141f38e151bfe1c2c1d3838d01de08b411f80070b72092443881150cb5014e53687a10c9e121c1274043889a153c028402394de11d43d183850929001e0d981b106b1000e53a809100463b1c689800717fe08046698085000629ec53c885f0cc601542758a71083233a46098749039a336c67888bd0086320c10e89051b5a08c42098323017a0a945368a73062a130402c84df0bbe092c2d7805d14f2000c2608d13000e2ffc1008cd3010a29ec42f866300aa13ac538841919d2304c3a481cd19b633c445e821d120a36b41188413064602f41528a730bbe092c2d78db91d8e246c01f8da3138a325c7008e0b064e17741d0805280bb38dc7058667107e0d141f78e15138a380202cc0231d8e344c0038bff0402334c042800314f629e442f866300aa13ac538841919d2304c3a481cd19b633c445e8043190608744828dad0462104c19180bd054a29b45068a7d12361d1c0b88a6f1932090c06c8a0501ce015c15182c103d6092c7438a7910be29ec5068a7d0cc629c448d8747048605c406c8a0501ce015c493844114e60acc2608e9f06be01bc4e2837d1c020ada011cd13000e2ffc1008cd3010a000c53d8a7910be198c02a84eb14e210646748c130e92073466d8cf1117a010c641821d120a36b41188413064602f41528a6d141a29f448d874702e220d42608e9f09fa119402c84df00da29f453c8003000e29ec506891b10be05c43318a7109fa29cc00f805d192e13046898bff0402334c042805509d610646748c130e92073466d8cf1117a010c641821d120a36b41188413064602f41528e0b0b5a29b441a874708ca016426f89a50256289c18a8e9f1d0e368c067824b0cce0bdc1f58e011c2a288c4858db907420c64748831d1d4e172c0558e371d663ad435182a711e616f44ab8105101a008c170406d9bea09442d7806d10be29f43a380d9032e0172036cc97058207ac6ff832700d238dc41f83451c16385440a89c9063a172c2c78da307d501a63398a6d0cf223cc0a186b301fe192c322810502f9017642f8243121a07cc08482d10ef501665388a7d14de009c12180d904ce21443fc40438006001c53d8a7910be198c5388043190a29cc53e80291d8e344c5ff820119a6021402a84eb083233a46098749039a336c67888bd04ea0fc44828dad0462104c19180bd054a325c18a84c11d3e3a1c6d180cf049616bc6dc89c51c020c9c17b8e0b1c2a0a14511817b06a1014e18c8a23068a1fda021ca7314fa001c53c800314f6217c0148ec71a262ffc1008cd3010a198c02a84eb14e210646748c130e92073466d8cf1117a09d41f889051b5a08c42098323017a0a94260804314f6000c53c885f0cc629c413a8a6f14fa29cc00d85df0496382c0958a7910be20d45138a211236269433c899913621b5c4c98ec7141a3a7c74389c51c020dbc71b88f30b7a01fc011880c808737d412885af0bbe37fc19389c50bb6288c1a287f70632382c2c74029856613f422288510dbd008e44683628037007c07c400794f6000c0038a7910be0b3438d8a6d14f2217c3278375134a1cfc007ca6d0f4211aa003ca75012229cc53c800310be001c48d8a13059a006c1ba871b106a289c5108e87004600a40218c85001d010e48d812b0f42193c4d283df0e7e26c408080eb127d008e7438a7314f2000c42f80071236284c166801b06ea1c6c0118c85001f003c71b8a790006130453983151a262ffc100885f000e304c3a481cd04c6368c13684eb044a36e446f8a330146259411a85af0b6a00a47638ce914e23a7c705866706de20fc700890b138a172407282fb016609d42b98c971d7e05ec252402994e629f415984fd088a214436f40238c9e2694313873e80370acc53e8a710e8e0654537824301b211d407781f30372008c502806d08b20564034834f02d6049c09280750522029c42a82e6801f29e4001885f06ea0b3438d817c80070244001400794561c441c34003808629cc53a800f1bee0c546dc8bff18261d240e682010442344c0038cd301d216a41ff863309d629ec53c8e9f0052000c0218ec7003629cc53a800f1c1638dc6fb83151b722ffc6098749039a08041108d13000e334c07485a907fe18cc2758cdb14f629e474f8275192e09fc239831b00a500a60e4831b1d8e382c71b8df70051014e6fb89651bfe0dbc7434043800e006c20c818714e629d453b800f1c1638dc0018df7062a36e45ff8c130e92073410082211a26334c07485a907fe18cc2758a7b05660e3c53c8e9f14fa007c07c8a6d1906072426f867911da0c6c225804319d20bc43858dff033e385441f834500a60fdc04988510ef6043c74380d70a26242c14680c50b9202dc07f81230dce1b8c05984e5096620541b98339084e163c64b865c80a737dc6dc8d1317fe08046098749039a08840038cd30c6613ac53e801b14e629dc53a801f01f2072418d8c8311da000c53684df14f20e3c1598a7b001e010c178870b1bfe067c18a80e90b520ffc2258e37107e0d1467484191c163a7c0298a7b14fa03e453689a50cf213f40c380670ef6101c6d185390d86055a029cc970ade) (ReplayFast.packedGroup 6 0x38dc53c8e9f14fa3b1c42b8979021e1eac3fa82551d0e205448585c9067227142c7404b87c229b2020c7bb10ba0ee446c854f0539005e0258c991a262ffc100800719a602146098749039a18cc27580e90032072405e8c8314da000c5278e0b1c6e291c5208a790b3e28ac2808e9f1d0e0104500805907ee1ac426983930532015453b8a6f14fa3a1c23a8a731c160acc6fb801f002e014c3bd40559d8e010c02a832080b32ffc6898c130e9207241008cd3010a073431984eb1bee0c6c53b8a6f14fa3a1c04a847501d202f41ff8a730006293c7058e370566140453c8e9f0eaa109c197833300a63b1c1e089651bfd010653c800314e629dc527801914da29bc02585bf000e29f47438c991a262ffc1008cd3010a304c3a481cd0c6613ac07481c9017a382c71b8b3f0b3e28ac2808e9f13ee05c402c83f7073e0e741bc86b107260a640208c8314da1d246098bff025e0c8439e833f0ca101060218ec700ba29dc539838f056614047638857003e262c08481750ef6120c49d84550f560104088888e80bb007c1df877b035a01342034059809629e4003817100062cfc51589f71bee344c5ff820119a602146098749039a18cc27580e90032072405e83ff14e629dc5278e0b1482291c5368a6f0b7e0c6c0c48a7d1d0e02540498475134a38dc2cf82b3062a140474f8755084e0cbc19981071276016439e8243037201cc03c8239045e0104430863b0b26097c30c80d10cce0f44763898d080e031408c405994fa29cc53784271b723a1c64c8d1317fe0804669808518261d240e6863309d603a40e480bd190629b46fb80030a0229e474f8ce7025e1c2c0218dff1d8e215c70a84070f560314037809d03ba096c25588150ca2071a02ac80f118e1942029ca7d14de03540498107012a06440018a4f1c6e344c5ff820119a602146098749039a18cc27580e9039202f41ff831b031216d42df8a6d148e29042808a791d3e263442884070f56031404e80ff0cce20fc48585c900a629bc21b8707022e23fc104815e80a7254c75f80b705de02cc25983731c2a25946ff404d818a2982025cc991bee344c5ff8201000e334c0428c130e92073431984eb01d200640e480bd07fe320c5368003149e382c71b8a471482140453c8e9f008e3a1c18d818900860c84656817b112a018c21640439bee0ffc18d81890b6a1c2c20880239bfe3acc75a86a31c2a0a5416540199bee001c6698bff040202146898c130e920734074863309d629e402180f107fe36e43dd80030046274c4ea8a0108c629cc53b8a4f1c1638dc5208cdb0b3e0e3c1598a2b0a023a7c53e85bf0126025406382e5009a00a40258ec7192e09fc239831b03120154743805311b20fdc00c8da303b101562808a4f009a08b47058629147613943aa8667066602d44278e870a621cd41e84053845a0cbc19980fb00b20a5a026c187031e28ec19987548087000c01189d313aa118c5398a77149e382c6898bff0402001c669808518261d240e6863309d603a466d8a790b3e37dc51585011d3e29f45378c9902da09fc16c80bd07fe0c6c0c480530a0229bc0218ec7012a3a1c077847514ee382c1c7818f042e0644199814b092a09e4026809d072210b2029c5bf009709d404a80ef045a0acc2dc824910e228ec3aa8333016a213c025820700dd008e003822d14e629dc0018a4f1c1638dc59f8a471482344c5ff820119a602146098749039a18cc27580e919b637dc53c8a2b0a023a7c53e802313ee1c8c39280291d8e014c07883ff00aa325c13f84730b7e024c02e8e8700da167c3dd82e51b72153c6d1886105620762036c245000203ec14b80590ef5017602a800719a6339c1f88003167e29e4515802313ee2ffc6098749039a0bf46fb8201010a344c074863309d6014c07883ff14e6293c7058cdb192e09fc239831b031229f40148ec71c6e14046fb8e870b6a368c0e54059816a075a02aca7900a629cc53e8007004605c40148ec700062cfc51589f70e4a1c8c2808a77071e08b401a8bff18261d240e682b308ea03bc13a80730b7e0bf4743824d02a6015453c859f0f760b9453e84751bee001c6698bff040202146898c130e920734074863309d603c41ff8db914e6000c5278e0b1c6e291c52082b30a023a7c2a78da310c20a74158842700ee10140ec4055848a00043bd80b5109e07fc1d2828107ee1c22029ca7314fa001c53c80291d8e000c5278e0b1c6e344c5ff820119a602146098749039a18cc27580e919b637dc2808a6f193205b413a827f13b2339c74382d9086202f41ff831b031216d46d181ca8073010409c4023845a000c5278b3f14f2167c53b8a73071e0acc515885d10e621d44f488d9012e0fdc01187bb01ba01442a783b90282250c32c818700a600e2011c003149e29dc539838f0566217446c83f70a02025c4f48a79008e382c71b8d1317fe08040038cd3010a304c3a481cd0c6613ac0748cdb0b3e37dc5158e9f14fa29bc64c847501de05b413a827f00463a1c16c8335017a0ffc2d685b50636199c41f83d107ce3acc75a8e15083e37fc237870a80a707d43a94043888a21441634007812229e412b8a0f0e22000c59f883110e6014c53c825714e60acc0018a77071e283c418885d012e293c46c83f7008629bc13a8df714ee36e4539831517fe304c3a481cd1a26)))) (q (q (ReplayFast.packedGroup 6 0x304c3a481cd04da13ac1318e37167e291c5208a791d3e269407880191906005c53e800714e229dc00c8c8319d21d245ff8c13039a326413f817319e2382c689838d00be0094539801f033a070a012cec714f2320c6fb8d1317fe08046098749039a098c13684eb01e20ffc6dc8003149e38dc6748a710a023a7c74380431b4612940bd81d8802f076c0c3831b1d0e005c763898d003e009c0848843015a03f401e893b021a0f3c0f08053087a0314132821b050e111a00ec27514d9006613a8a6e800f29ec2df80911a262ffc100800714f220cc6698085003a3214108863309d603a45398a7d00962834515885f0cd6065453680291d8e006439287231c6e130418a80030a02304c47687491b7203c40128a1b1466008401a8df5063616bc705866707da205470a89651bfd00d60ca87bb0b3e0b94063822d0e4a291c5208a730566217c515838f012a00d42cf822d167e283428080f5131225ac06e822701821f843f788d5109e075c08d80570dde0eda01ac03511b20fdc417860f10fa22fc30d86570dda1fcc2954035868e0d240cc8332804329b43dd822d056611d40a680ef00020a4c113824502a6153c14e82fe803b16fc0488021003229e433c8007141a28ac42f866b0006291c5208a7d003a1eec063859f05ca1c943918a0d10be28ac23b84650fea12141aa8417037a09142a785330df20ed41ee81d50e5e09aa00eca79000e29cc18a8a0d1456217c33587230e4a36e44198cd317fe08040428d13004203b407485a90c6613ac00c84df19b6325c13f82d9143628cc02587bb018e0acc71b80031d3e017439a85011d0e00744c58ec712ca0192010c0910b7e29f453c8003000e217c5068a2b0cd600643dd87230e4a11d42cf8679134a291c5208a730566304c02e82e5018e01546898bff0402001c53c883319a602143a481cd0c6613ac5068a2b10be19ac39187251b7229cc18a80e90b521cd453e80030a02012c00c84750b3e06541598e371d3e0e3c743801d13163b1c6d188df146601944b281c9045a03bc13a8227006a0bf412688bd19fa00840ff840c80ab19cc35982530cae192c07f827502fe0edc3a084330a9e26c4370401d934a189c122873f0182192c50b401997fe08040038a791066334c0428a0d1456217c335819514e6012c1598e3709820c5400185011a2629f45378c990102336c074863309d600645368c85003a024411680ef02da09d401480a518260e9c11382d919ce3b1c3a4859f1b5a09242df80bd04620a946dc870b046a16bc7058667107e0d141f389ef0cba0084255887d07ee01ba00cc5bf1d0e29e400380191bea344c5ff82011066334c0428a6f1932020431984eb01d2336c0258e37098229cc18a80030a023a7c6dc80f11c160ffc2d685b500aa262c7638da311be2844333883f07a20f9c0bd8e151bfe25941fe82d880ab3a1c0488e9f009638dc7058a79000e130400c8df514e60c546898bff040220cc669808514de3264040863309d62834515885f0cd61c8c3928db91b46237c5088667107e242c07480f107fe16b42da87490ce6269466d8a7d08ea0acc0018501182609fc02e83d90ca225946ff8e15102a0f9c1468e911d8e3a9c4c6802905aa320c39a80590a76190200cc5bf009638dc53c8007098229cc70583151a262ffc100883319a602145378c99010218cc27580e919b6000c2808091182609fc3a483d9017a36e450d8a330b5a3a1c2da805519063a7c00c8a791456001c42f8a73056628343358a7d14de11d4048805d1d8e29cc53e804b003e000c4c68e8700aa320c53c800714de02445ff883319a6080464c808119b6304c13f8d130e920f6470589a5141a28ac42f8b3f098201642718651082e1f8c4f2401992ca08d400c405d81c2038c3a580570d4204e4396843880b3368c71b8a73062a344c5ff8201010a29bc64c80810c6613ac07480bd1b72286c51985ad0b6a000c2808a791d3e29f40e88dad0e16092c333883f121617244e289ef102a0a3474880b71d4e0bbc16a80b30e6a249c259854109560c2c0568ce70515015653c8007098229cc0258e0b062a344c5ff82011066334c0428a6f1932020431984eb01d2336c00185010122304c13f874907b202f45208a471b72286c51985ad0b3e2834515885f0cd6065471b8e9f14fa08b407782750052089c6738ec70b7e09242188e8705ca16d44b2823500ca113c40884bf1389012e52780028033368c4b28db904020844110863309d63a1c0ec844f02f6100a003c00714f5005e6fb83ff0896010c1908cad02f62254031834a800f02446fb8d1317fe08040038cd3010a304c3a481cd0c6613ac0748019039202f41ff8a7314ee000c5278e0b14f2005c18d818914da19e426f83c90f76320c71b8a471482167c1c782b3145614042df8093012a031c020804b14f229cc159838f0006293c53683c90b7e01043dd80c70b3e0b9404a80930cf226947058b3f148e290451585011d3e29f4743805514da19e43dd859f07ee0a7443e86c3077901563aa8427065e0ccc0688953020e064433383d11d8e214420387ab018a01bc07f825b07ba1acc0df821a8097325c0e8870b1bfe067c70a883f068a012c1f38ec712f21fd443e8a03000614045278e3714f229045238a6d0cf2012c1f38a771c1637dc1978333032229b433c8003149e) (q (ReplayFast.packedGroup 6 0x23b40fc80bd14da137c53c80170982000c5278e37167e33a45388a73062a140474f8e87001e334c20c82f11b5a08c4152801f046a00742d78df50b6a37fc6d18327107e242c2e480230006293c71b8e8714f2005c2608d13000e2ffc1008c130e92073413684eb0036320c10a801911da07e459f800f14da137c66982f11b5a08c413180bd054a29cc18a801f046a16bc2da8e9f003a37d46ff8327107e242c2e48a710a0227144f7881507ce3b1c03389451c16163c19c4023992e0bd44f78815051a3a4405b8ea705de02cc2598db908150076689800717fe08046098749039a09b4275801b1906085400c88ed03f229e40018b3f002e003c53684df19a60bc46d6823114e60c5400f823504c602f41528a7108323a1c2608a4f1c6e33a42808e9f1c1616b42da801d0cce325c41f890b0b9236e42b789ef102a0a3474880b71d4e0bbc05984b30616368c145401f9b46033a00eca7d14f2000c280800714e22cfc52780170032006c0078a73012600745368679134a29cc033801f10a2025449e8607018a14e442386bf006d00767638e371d0e13046898bff0402304c3a481cd04da13ac641821511da07e453684df19a60bc46d6823104c602f41528e0b0b5a16d418a8235138a113a007ca6d0cf22694506800f0f42193c0aa8947003a0ddc25784fb1112015c3b880da8037344c0038bff0402304c3a481cd04da13ac00d8c85042a006447681f914f2005c6d18dab0462098c05e82a51d0e13040018a4f1c6e33a45388a73062a140474f8a7d1c1616b42da8023000e09d45384023992e008c42882b480473b1c4b28235081e074c227401b802e29e42608d13000e2ffc1008c130e92073413684eb04c6000c5278e3719d229c42808a7d14e63a1c00d8df51b4608941ff8023003637d46898bff0402001c6098749039a098c13684eb14f2000c5208a47167e005c6d1822507fe217c5068e87003213045398a4f056638dc53885011d3e29f42c487a1100625141438025005229ca012cec704ea325c15e827f03f236ac0f2802514e60a9c0ad895300660e644b3402586c237fc2ef402399a6106413a802919b60fc47638cf1044624146d581e5019e16bc6ff85b5064e20fc1f385db1389006e743801914f2005c2608d13000e2ffc1008c130e92073413684eb04c6000c5278e37167e33a45388a73062a140453e8e0b003a334c20c82750036336c1f88ec719e2088c48280bd1b5a08c415285ad0b6a368c0678235089e271200ec9a5141a095c3d0864f128e25141bb88090f1a18d4129853d0c7d006600e8df50032320c64c8a6f14f2005c2608d13000e2ffc1008c130e92073413684eb04c6000c5278e37167e33a453885011d3e3a1c0118cd30392106422980bd120a0ffc6d682510b5e16d40128003149e38dc7438a79002e130400e8df51a26001c5ff820118261d240e6826d09d6098c00c8a71167e29bc01181c9017a0ffc20c8ce919a6114c4828dad04a216bc2da8a6d190629f423a85011d3e009c0338e0b128a199c4a98da3107e1714217890b1bfe3afc70a80b706e60e6c17740259d8e368c2178dff064e0d8441f817b07f60f9a011ca6d134a090c5068589001e1e84327818706ee22b444483530ced007600c8c83193229e400b84c11a26001c5ff820118261d240e6826d09d6098c0018a4f1c6e2cfc6748a710a023a7c53e8e0b003a29cc280809314da26945378243167e2634033801f007a25140ce8407018a14e4423880902d224c200ecec7004629b44d28a0d04ae193c00e402399a6072420c8453017a24147438dad04620a942d685b51b4610bc1b6840f089e05ec17a401d94da1e841bb88090c2a093a00cc00714e209d453740178006293c53b8df7002e00645368c85003a3b1c689800717fe08046098749039a09b42758263042a23b40fc80bd07fe14047438e0b1c6e29e474f8db90636112c2da8da312ca008c0ec401d800e29cc53e801b14e1006600b800314ee37dc689800717fe08046098749039a09b4275826314e2006464188ed042a07e405e83ff003a00946fb8d13000e2ffc1008c130e92073413684eb04c600646418215002e23b40fc80bd07fe29dc0018a7114e6293c00e84df19a60bc46d682510896106433c89a50a02382c71b8ce9062a29e474f8a7d003e3a1c2da8db90e1637fc0cf8e15107e242c2e4828d016e0bbc05984b31b462714106858f1d220ce47538541061602b464b828a804b3a1c7638df71a262ffc1008c130e92073413684eb04c6320c10a88ed03f202f41ff84df19a60bc46d68251089608c40018a4f1c6e140474f8da309620ae200ec679134a382c5278a73071e0acc71b8b3f148e29042808a79071a1e843278149127a122427d8da303c220ac27286e50dd236ac0f285ad0cce20fc1a2801d071a0acc1c782e30626254c3278a0f134a3a7c0ae842b055a3a1c4a38147095e18b41a183db0132011c52e401d9d8e0f9c70a8dff0bbd006653e8003000e29c453b801700323b1c6fb8d1317fe08046098749039a098c13684eb14e6140452780f107fe36e426f83151d3e3a1c6d188df142200740a8827f04ea325a00ec44b1c6e368c6d5845c8033006c5394017800e29c4537801d000e29c40018a4f14fa29bc23a82430372194c64c8a730a020acc53b80931c1637dc6898bff0402) (ReplayFast.packedGroup 6 0x28ac43e86570d6201442a78009123608cc3f883b7037a27b43b2876908d1003653d891b14e6000c53a8a6f14f228ac048859f09f2000453e806d08ea0cdc1598331096e064c41084a3099600740018a7d00020cc427c84b70326128c2658821123629cc53a8a79145602440368337056600342de886f03020a640088a6d134a168c00d824901260dfc08382190111006e53c890710de28ac2cf8a7d08ea0cc41c7824104de006c12e817f004e277c14482ea803b275c182809307ee16fc024877b020e033406a83cf14da03144d2801d049201e414b816105f220e405082c2803b183c00e89df13e214240bf8240803b18a43f8845713ba0772008c095019a004411d401b8b3e060448386ca801b00040018a7d14e629d419b800d079a1dea006c091027e29ec53a801b0f76000c0c984f91236283400084b703d20cc45398a7d094620840a38a790b3e002403889d70b7e0fdc14e8a3b05ca20bc1f986b10a9e27b445f861b077e1da4006401b800629ec0c984f9123628340008a7d14e629bc53a833714f2167c03889d701260fdc04a877b105e17c406683cf110a0134536400d837a2072000ca7b14ee000c00084f514fa0f14539809114f2003453a82b514da269423287bb141a07a43398a2b057619e42df80c70072005e53686b302de094a006ca77141a000c0f48a7914e6000453e83c5027e29bc23380f3021229b448d89a50b4601c453a800d0492006c00b400d8b7e000c0c98a7714fa16e400682390ef6251409082871479006e001833b14ea29f42338a7305760f14079802f06f21dec12d80b100dd005e53e800309ea29cc1e2846701e629b453b85bf00ce00ba000c00314fa00041e583cd0ef5000604880170f7629dc50681e900021c4453c859f145619cc0f8802b0cb6094c32b8752800302440108c9704fe000c27c80170f7629cc53a8315123629dc5068df517fe08043a48c13039a088474f8cd30c6629e42cf8009003613040388d131b7238dc01280e909d60c6c05e83090b7e031c172801f09be01cc0318e0b0cce20fc1a285c50066005c0108a79003e16fc53b8a0d123601c4001819309f21eec53a822d0002015c3b5804f00cd000653b8017004229e400f807314fa29d44d280910f76167c2df82e5018e28340f48673001204fc12980010cae007449589b108660eda019cc830642265c4c38e15102a272402a804705de012c75d80530b9627142c7401f81221eec2df80c717fe304c3a48c9704fe29dc001801b1a260094506891b00e238dc0f486730982064c27c8a7314ea0acc18a8e9f14da32141168e0b0066015c3b5801f009f123c04189c28067334c10081cd044203a431984eb017a37d46dc831b0612199c41f83451d0e242c2e486f10e6a0c8402a8997138a011c4c385db0b1e0bbc40a85cb00961a2c1854021812229dc506891b14e6000c53a8a7900e2005c00d84f905661eec09f81e914fa064c2df8095009e031c0668275067a09a400f8021134a0002015c5bf018d005e5378a7314ea246c53b8a0d000607a453e8a790b3e006c515867300e200ac0f887110b1216fc00b803314d9005e3d08017082900ce27c82b303d203344ae827513861dec1248a3b02420194054402d808e012c177402b94ee000c5378a790036283409f8a7d005629b44d28095009e0924006833d14ee00ac536809114de29cc0018a7514f21304506891b00e238dc00d80951c160c546fa8db918262ffc64c827f0e92344c0198c8303d229f423a82b30b3e28ac339802d0642265c4c38e15102a024c6698e9f0ef60c0c3e28e8719ce0a6c0e3400d8326096408183cf001a16e41648245047214f40464073948204aa027ca7314ea29dc53c85bf14560acc53e8475012204fc0f4802f00731a843a580390b2500be2df800314fa29b44d2819314ee28340f48a790ce6246c048800104b20f3c00680c50592091414f8169005e094a000c5bf14ee283400181e90ce6246c0488a7d0ef6000409082870d8e29840c283a90c8a013a038ca4f0b7a01c2016c02d09c60c34212402b97fe08040488749182607341108cd30c6629dc0018a7314ea29bc53c801b1a2613ac07480f1098237d464c827f006636e418d8309032628340f486731456167c53e84f900da0acc23a831512363a7c0778237019a08ac4ae82751386092467385bf0ef600ac14987c51d0e0a6c4828997130e0c9c17b8e0b1c2a288c48585c900e638dc40a868b00ba017c177804b1d761a8c20d887d061e0aba039ca4f00e323cc3e982e080db0934268839f029d019e53982b30f1a0cfc032401f81c2038c19f801f00cb0e541c440638b3e0a9c15887350ec2069a012ccd3004a072202fcec108010176760838080b33b0425940559d7e0e02029ce931d4d012e76384d6808f3b1c2ba40439466062201eca330b5d00de11e85ae804b00941744035831a032a019c02507b100ae21883f0805309f402d400992220022013c21314e900960e68172801b00041bb800d0ef5008e1e2802a803f0fd453b401d94de19e43dd87f4803707a448d8a0d14a21f52003ca6d14ee269450e80068007000c0028a78803306d420340178e221d5c3524003800629d2007c7a108e1001e53b8589055224dc1ad400394f616fc0488d13000e2ffc1008c130e92073413684eb04c6006c64182150032))) (q (q (ReplayFast.packedGroup 5 0x88400087750022001408e8d1309d636e400d8da311be29dc260826301e237d4508803d1d0e16d42e2800309f2095c53e801d0c9a246c4d287a100c21bcc0698892803b321405186ab130e0c9c41f890b00aa00b475d868b001e205200bc0f7015d003e7058e14800f283c3398a77001229b44d286790f42193c039800f09f6219400b80070dca1ba422b85950a6a151a00dc00114e229f400184f90035005648d8005141e024412b80110b7a241c527886f003a00045388003002a29f200eca770b1223cc0be851502861c6400e83010c322294089401d90de293c507809f1036206431f835504a61f8c44d401589f2135418f80de800b000c27c8005000229c420c8ce917fe02443a48c1319a6344c00a805b120a29f4001801d003629dc2608e871d3e36e40008a71083233a45ff80910e92304c0e68cd30c86344c45e899714e629d418a820104421dd451a8a1b054205dc19180bd006e29f4001801b1bea261c1938e37107e0d1448585c9138a176c40a800d0b96382c2c7401d94ea293c00e89070b7a027c0018a7d00620f341e5877a803b29cc0008a71000629f426a8a7701be0cdc1e6877a802b0004538841919d22ffc04887491826073466986431a2622f410082210eea28d46dc8a1b14e629d418a8177064602f4001818d14f6004453e84d51d3e0364121832504ea039c7438a6d1906382c26f82f305e2265c1508043002a246c527803e802b38dc2da801b14ee37d42608057130e199c4938e15107e171440a890b0029006e26a80df012620f2008ca75000600045388a7d14de004c00883cd0ef5005634580551d7600b2008c09314e229bc12181a114fa11d400981cf020e0112006c05300ba011c177804b1d0e0c2a000ca7b012200443dd8a73001a0aec00184f514fa0f140008331071e00541c485bf07ee19b43608a790b3e28ac53a82b514da0f244d2867900820e4c00b4015802229cc006800309ea29f41e2809114f229d415a803a802329cc00682bb000613d453e83c500020cc4537846701e60b3c0848a6d088610f42d18a75066e01b453c801509ea29d403682bb078a0b3c21e844302120cc4483886f0d62064c49d829902c600440b24015860a02543bd81ab01aa058c22a8205044e01ac0b040118e3e116a006c003000229cc53e8a75066e00341e6877a801b29ec048800d0f7629cc0008a7d000629d419b82b309f20e3c008891b012200343dd800309f200041988a7d0b7a29e42cf8a2b10de241c00a84b71042060443e87f10466195c0bf89df035a060c1db401193ae024c53c83f70b7e02543bd859f07e60964172861b008200d43dd8a790b3e) (ReplayFast.packedGroup 4 0x1aac4c38e15102a1a2c10081cd04421dd40bb8a35064602f40f283090b6a0c9c41f890b0b9229b4002800314fa0f1403d84df14f6152c4e2858f0b960c2c02c800b00be344c09187b5085200240dd400f94e2063453e82430026008c3bc877b00321cea003ca7d000a000c00083c500f6003453b81e914f2001c53d400d8006001427a8a7d078a29cc15a8a74800b29e453d8004801329cc53a82b3012229f47598eb50d461cd44a989570df20cfc1898a28800b3a1c2df80151c6e29cc53a831517fe080404887491826073411080010eea0044002811d1a2613ac6dc801b1b46237c53b84c104c603c46fa8a11007a16d400b8009141e000c0f486730de213e453881a119d23a7c53e801d190a028c3558987064e20fc48585c9001e2054006868b0b9601740168ebb124e0c9464b84a5138a382c2c7401d8f42251200bc011000a006c53b81e9000e162450785bf000629dc0f4800114e2068453982b3012229f412d85950c2e230406183f310ee0a1c1fb812112be23643bd834f0926005a004c0050036283c53b81e90ce6004448d800904ae094c326801d0d1e1a2406e873f0fc2268c4cf86c70a4a22fc1c5819b034a1b5c3ce8902803b001400d8a7703d2283c33982530e6a3a7c00a8e3714e629d418a8bff040202443a48c13039a)) (q (ReplayFast.packedGroup 2 0x13d40038a7d000600141e2800114e2135406f4007800a000c0008a7d078a01ec53b8a7b141a00340f48007149e01a453c40078b7e29cc0018001000a13d453c8a7714ea382c0078c971d0e0c5471b8e9f14ee13046fa8da3000229c400384190122304c5ff874919d20034641843b05e6334c01489851b72) (ReplayFast.packedGroup 0 0x4580050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400000500000000000a000000000000010084000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400000500000000000a000000000000010084000000820000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400000500000000000a000000000000010084000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 86, 91, 100, 157, 159, 204, 206, 230, 235, 243] 0x808400000500000000000a000000000000010084000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
