import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfe17c2781f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e234467891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be27c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20238460881)) (.fork (leaf 0x15e29c4782f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15224444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a22c448889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622b45288d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2e45a835) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1cc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc54839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc31833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10c17b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19631c61883)) (.fork (leaf 0xda19422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16e27c4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x5d03a)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d633c6584b)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1e639c728e3)) (.fork (leaf 0x20220430841) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2d452835) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43b839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x19e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f821) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1101c7)) (.fork (leaf 0xe21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045e8b1)) (.fork (leaf 0xd219422825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1922a444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc35863) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x2022043c871) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722d44a835) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xee1bc34867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc48831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x10f18d) (leaf 0x134838))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1da394568a5)) (.fork (leaf 0x1822e45a899) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0xf61bc3686b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130830))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc52895) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc2b837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12589a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x20230440841)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be2844f89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1021e434839) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c437851) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61d439863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xea1541a815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045f8b1)) (.fork (leaf 0xda1a432825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d432835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x85)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43282d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625449883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10f1d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61b43584b) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4c821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8d1)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c457891) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc4c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc5582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43d86d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1d432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x110197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x1622bc568a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3a472865)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219431845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc78881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da344668cb)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c62ac51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ce394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1722d41c835)) (.fork (leaf 0x1ea2f45a835) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4d897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15222414809)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c43786d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a473867)) (.fork (leaf 0x15e27c4788b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c63867)) (.fork (leaf 0x11018f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234466851)) (.fork (leaf 0xf61dc39833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a232463889)) (.fork (leaf 0xe21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10e1dd)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1b432845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5602c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a626c49883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x20220438861) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2d452895) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12689c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16228448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61b435863) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc56831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45b839) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239464869)) (.fork (leaf 0x13e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f460881)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c436869) (leaf 0x12781e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15e27c4780f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5589b)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1101d9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8b9)) (.fork (leaf 0xda1a432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d432855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c718c3)) (.fork (leaf 0x19224444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde19c17827)) (.fork (leaf 0x1722d452895) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39863) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62bc5588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43d875) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1b432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca38c62865)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a899) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2644a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7e881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ce394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2d44a835) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10f19b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1322240c809)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x10a16f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e859) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c53867)) (.fork (leaf 0x10d18f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466891)) (.fork (leaf 0xf61dc39863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1a432845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10a16d) (leaf 0x124898))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1cc32863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23a473869)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45688d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346584b)) (.fork (leaf 0xf61bc3582b) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c48821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x202384688a1)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1a433847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23646b899)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c634c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x79072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b899) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023f478881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374688cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x123896))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xea1942a845)) (.fork (leaf 0x17e2dc53897) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be2844f897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045e8b9)) (.fork (leaf 0xea1a432825) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d639c71863)) (.fork (leaf 0x19226444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10e1bd)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x13625c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023846c8d1)) (.fork (leaf 0x2022043f841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722d452835) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1d239c718c7)) (.fork (leaf 0x10e18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b839) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13225c4a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19626c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a839) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda19431845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa25449815) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc70881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18622c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x19222424809)) (.fork (leaf 0x10e1b1) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c437869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x12223c46889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434865) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x10f1dd)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5702e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x1a62cc49883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d639c728e3)) (.fork (leaf 0x20220438841) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x720dc1a833)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x18620c21803)) (.fork (leaf 0x1822c456831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c668c9)) (.fork (leaf 0x10616f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19a324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca19431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239454869)) (.fork (leaf 0x16e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xde19c27847)) (.fork (leaf 0x16e29c4b837) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xde13c1780f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1021c436851) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c71867)) (.fork (leaf 0x19e27c4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2843288b4a87733b5477543b59e7a07ac79f43b19f920ec21d9c9af0a4614ec5ac437786ee3f4a1d8c3771fa10db61b68b56875b14e429443958a522ec428f42d185a221cc5ac43878a72148a1c2c2290a490e0e29f852486c32c2c1b0436d86d62eec1b643819eee121c7bc437b9f7a153c7df437992d62d9a1bbcfcd042e3f3a1b9ca7f11420d021b2ca7f06590d8e3cb879503750d8637087c08677248419d435f8f261e440dd4341938229aa19ec18903750cee48f81ba83ef07dc5a7433988be2eec230433790de2b644ec433396a22032198ca7f15320cb64508a6482db05b43668b588657148c5ad432583ae1e1419243298dbe06ea193c1d7064b1afc35b4323873a0e640de431f83e22d3a18ec9c9139606ea18cc95b12be073218bc121024606f2188c915123206ea184c07b01d90c167f78ffe84df09bc725430384de3922180c26f1c8d0bfe1378e4485fb09bc721415182a2358217dc1511abd0be60a88d5c85ef05446ad42f582a23562111c2231aa50bce1118d5085db088c6a742eb84463532172c2231a9508ce1198d3485c708cc69942df846634c216bc2331a5d0b561198d2c85a70a2c66942c785163342161c28b199d0b061458ccc857f0964658426984d2328215ec269193d09ae1358c92852f09ac648424b99060a5c1258c7485730a5c63842b79692181a15acb450bc90ace5a182d482df2d0c0b742af9696027c1fc8112855b0bbc1a142a18d4e1aa45b3429f90d6288c44e429d822e2d2a149ce5d1cbe0bc2137ce3f00063902131c7cf0fa21f4c3ea81cd1216243c5b3425b83da2d3a129ca93169e012a11cc07b00e508de4e689cf037508ce69481d71a55088e6a386e31a91087e69b8b9d1a7105466aa81e31aad03ee67e80fb19fd04360868d0f19fa33fc10f810d04f60a2c68781511986334c672810d1a2233b467b421f99ae2e5466c415199fe33f465c8b8b1975043614e810d0516335413d8cc704de32dc1348ca702a208cc11b823904a6088c10f8ffd1ff630da10fc21f1889088e1118c5284a7096c62e423984a631aa11bc23918f508ce1198c8a82a3098c64c410d851609ec12c826904d633a46758cd719b2334c6618cc5197232ec6598ca119260434125823718e631d46378c6302a23182086cc8318fa31fc0868292853b33b467d4297852e317c0e88c60852f08dc63142938cfe2d2a145ccc903be332a13dc25904de32d212cc27b051609641258237190a321c63f8c7318ea31bc631814d18c10a2e1358c9484f709a4651426f84de09ac1318c9684df09a4652426b991a076c64742699936074c64e4263846609646444233847208cc63c423984a608e4634425384b6094c62d425b84b6098c7fd8ff91869098e10f8c4284b7088c62842598466092c63b4233847208cc633423984a608e462c425384a609647fc8ff71865096610f8c4084a7088c627424b846608dc6324233847208cc62b42398472092c7fb8ff51861092e10f8c3e8473088c62642378466315411b82391fe63fc46164239843e30ea11bc223189108ce11982371fea3fcc6174237843e30f2119cc4b04472d1c623421f968630e210ec00917b2002a10dc00917ae002a10bc00917aa002a10ac00917a6002a0f5c0091792002a0f4c0091772002a002c00516ee001a0f1c00516ea001a0efc00516e6001a0edc00516e2001a001c00116de000a0ebc00116da000a0e9c00116d6000a0e8c00116d2000a0e6cb49168a2d8a0decb4716862d820ddcb4516922d7a0dccb43168e2d720dbc00b168200220dac00b167e00220d7c9ab001506b64d4800a8353269c00541a7912e001a0d2c8570005066e42980028333213c0014197908e002a0cac6f1000d064e376800683231b9c003418f8cd2001a0c6c65d000d062e32d8006831318b400141878c4e000a0c2c6250005060630d800682ef1864003415f8c26001a0acc611000d055e2eb800282ab173c00141518b9a000a0a6c5cb0005052e00385c70009051e00385c50009051600385c10009050e00385bf0009050600185bd000104fe00185bb000104c600185b9000104be00185b7000104ae00185b50001043e00185b30001042e00485a90015041e2cf8008820b165400441018af6002207bc56f0011039e27f800881bb103c00440db881a002206cc4050011035e182800481ab0c0c00240d38602001205dc2ff000902e617e8004816f0bec00240b585ee0012059c2f5000902c61798004815f0b0c00040ad85820002055c2bf000102a615e8000814f0ad400440a583360012051c1990009023e0cb8004811b0654002408b83260012042c1910009020e0c7800480fb0634002407783160012038c151000101be0a6800080db052c0004069828e0002033c1410001019609f800080c702ec00240618172001202fc0b70009017605a800480b702cc00240598162001202bc0af00090156056800480a702ac002404d81520012022c071000100f6033800480770194002403380c20012017c05f000900b602e80048057015c0024029805e0002013c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x123c7d084991f2d123e1de8faa86070c0c1fd8f3a86070ed47a3430186020fec79c4301876a3d1217fc2ff07f63cd217fc3b51e810be617c82ff052639a217fc49d1ced0be624d8e8485ef0bdc17c82931ccd0be624e8e7485ef126c74142ed85da0bdc1498e6485ef127473942ed89363a02175c2eb05da0a4c73142ed893a39c2175c49b1cfd09be13782eb095238ba175c49f1c790b5e18182d7095238b216bc49f1c750b0618082c1095238aa160c49f1c710af617f82bd095238a215ec49f1c6d0ae615c82f9018a34fc17642b99aca35aa14bc29705ee0bac16b8d3c852f35946b441ed858207b424782bd052e0ae4250439b9e063c14235839a80e7074c03c80728adf074c05f809900e50e1e1c38b5a877f075c1df442983a610a2201cb59090a100a11cc1d304710a7e002829e8adb1d8c10c8d151a261a9409984aa88bf0e4c5c4838c81ab2d6405b80d508bd06760f1848502f607ec0b2819c822f045c08d433986722d6205ec1df017915a628f8b5a8a5314a45ad45678e9e2d3a1b3c36716ad1596001885c842f085c58a421b8436165a2acc80b16a1155e4038b508aa7077c335454f927e2d5a2a5c93b16ad0b1600182c48a9324f45ab454783b6188a0f5c1eb1359150e4678b528a7b23345a9445b88b62d620a9c1d702a50da61b48b5686d70dac5ab436f86de2d5a29ac1e30ded14be0e980728063074401841f383e62d3a231c46316b1116622c8b5888bb11745ac446188c22d62280c1e30339085610a850083df07bc5a741c983922d320e1c1c3169901ae0ed806a837f06fc5a641c5838a2d320e3c1c7169914860eb86b68a3b27745ac451193be2d62284c735169914164628b528a071cbc5a644ff93c22d6227ec8c716a513ee10d8b2a89f3232c5a944f795962d6a10ec21d166113d64eb8b5889e72b245ad44f1958a2d6a08ac1151695044e0898b4a89df14845ad44ed8d322d2a273c1d30c6113963498b4a89c320245a844cd900a2d4216fc21d0b4509ae13982830f9500e601c8b530bc22d32062c2df018a347468f8d151a2633b40948cfd1a0633c413584a399ae032c66c40c5894633f42668ced19e209ac66b80c519b107060e08b4c89bb2d6c580878d08d1033e06780cd037113666cc875d1b350cde19b8b58823304645a5403d86860d1c170803d0379135e54984d394d2305c53044a189423202251c4a31a0d0dee1bd8fc2899f0dec7e044cd89463422247c48f195907b60f68cbc89972a2453444c996ae21bc4c48938898723245a944bf84862e7c12344bd9f3a2a547cf44b99bd21f5c6f544b39e06258478244b19bd21f746f544af87ae0f2a255c7690442073400281bc8953389412c8e22894f37dc6f48bb71bd5129675988f71d690e6e4ba8b66872f028404e87c0872b0f0c5c883cc858f20dc40242c380ce019412d42bf94f2121a0fac1f5169d0aae4ae895916cd0a2e26d81a3097509ee59385e684b32d4412c82ab10762d3a12cc83f169508ce1ca8b5a84472d3c37083fe82db101c0b5c16b02da2d3210fc6d90fa21f120a8cb4b053a2e2408e410d87360e5c5b240fb9d660d7475a40f9843e12940a8822304d2351411982c7057e043412c827b051634946898d2719ae33b407c8cd71a26034465440f99962331407d8cd919ae34546898cb9197603e433a8b4a81f7334c6608cd119ce33dc07d8d0a857f0afc67082c2858f33b41638cf71a1a043469344a59aca35ba10fcd831b0212946b8821f1ae512961348d4105e60bec171cd651ad909a617184a50946343413482c719f1129669184a31a0e33f467f8d211a2a2e5c68944a384d20b0e6768cf484d7092c66e426984960afc671424b8586128c252826904d6128412544a5891e32ba251c1ed197d128625184a1169631fc2fe8c7c89472d3c63f805118f9128663e804f18fd127e71881e91c65127673580051cd9126e73c830f1cf50fee79883fb1e6512667c984051f290dee1bd8fbf08623ef21bdcb5906f63efc2a08fbc86f70dec5ad44919fbe086c7f042d39fce08747f442c7857e339c16981ed04f6330a15fc2c70922123c15f449183da3302247cca9011232aa144c6e110621f220f8cde9051237aa0f6ccb9014232ea03bcb4f03da01dc0f8448b930e26145b344898a822aac294448794d2306453144839eee123c7bc4475914229dc533447396b2277460689de88df24dc5ab446d812e06f2235cf031e0a0e7c4be8b5688d32d6c5618c1d1595119e031805d048111962188b58889b14945ad444796b62bfc4e08ac2888b0e2c05a838e888326e44dd81ba887322845a9443195ba15045ad442f844a089c0dc4295903e0a545a64429844e01ca213c483090a06f2212c9091226073220fc93916ad10764ec8b58883309d40de4417810e03b2208cf77144e3de2207c97912fe0732206cb57039a18cc18c893e881329dc4538a62880f09045c08244880b2a045a9440382ca0ce21ffc747169d0fd65ac848502ca11821bdcfbd1f7e0dec5708b5687e3229c4e68a6287db2e840f9437395220dca1f4c9c5138606ea1f0c8a7118d0f7e6cf8db487ab37a413c8dea8237046c5a543d196a2203a1d6c41507590f3e2498b648783138c1a443bf8d821ada1decfa7042a3ea21cfcf03073e3c121ddcf771ef228c451981cc822f2d2c5c381168143) (ReplayFast.packedGroup 6 0x1c4e7a489c71e9519e669b816b1a7112062408b570cf22d4a339c67316a51c467ee82d28e1f09a4062462b8c562d5a386c4d91ae51c2e0b481c08e132d5c31c897f08dd0eb65ad855f07591c1e74f8ea68bff07ec2ff461d8d7e18740de47059602270456747039a2a04a4689470190ca107237fc2ef07ce0e4a32fc65f169d1bf60dd83e90dbe0c9a0acc4ed02b2139231dcb5b160613ca26ac6430c7512ee26a84ba8d5329dc35446fb94fe29b237cc2e905890b365ac82cd083a1bde53b8b528a571554296852a8deb0c2c378c3e70729028e05181bc8cd319a42a146ed8c9e1f32374c35303791b9e7bf8f8107023d9c7b546e5810e1a42108cd990422366a36ecde90fc237aa367c4d91b0e1272182cee31dee3c2a125cced049507b6182803903d91b367488ea68d8b36643b68d9a805f03c401780ec8d7f2d5c040839d06d91ae66cc82031b351ade78183af1e091ad65a681bd0baa00dc0e146b39eb63daa358c7e503991aa65ac8a7f080a1a1c5a646a781421f02335c66b169d198605086608d3f37046e44699969e1b542b381950f951a460b4823e8d1f14ec295467d939a19f2346cde90fca37aa207cf03081e3c12344c4c504291a1e0b4846083231f1c0c887c08d0b29fc531467d90c6159233dc30d060e06e233cce4d05a2393a33bc2cb037119ce79283151e4d120672685cf1c9d11fe240847e8ce31ae4290466b8dc22a4c111815f82be159a333c7cf0ccd19a65ed853c8c471f4431141339a2a344c09981390379199e3ea8b668ccb3bec7874663809200c20bbc50302ee1422330c6e30f81197e54982228cbb193c5a5465b87de0e5232cc5c1091e0ddc2c782e307620bea23fc47f16c9195e3e981cc8cab29fc5498a648ca70f245e083c48ca337246ee463d8986302427c463b8fa61f1a31bc6d50fa21f22317cb5314ee18b6437818189fa06042a1462b86320734434854e8c532d6453b89af0c4d0a2e260828a8aa32d5c4378aef083d11962a884648c4f2d64300861289932d5c57784c88c4b031c06481b88c471b643e4461f94e229aa0e1cb4d03862e6c0e4461d96ae0b3c1cc836e882f00d420b461b837210bc30b461982b605fc0a94429818e10a230bc15b033e054a309cb5909fe144443586c90399184632187d30c0f1f2c5f887c68417081410583228c03288c51281cc87db2d3c1f6831e882f0a4420b45e596ae17942ea808106d900c601a80c9034200c21d6c3ad16b517fe0b281c68bef08c411781b88be32d6c29d822b09dd179e12c84cc8ab320b440985588bcb07ec0ff83228bc305f40a9442b885a10ac0dc45d7837e2e940e045d583f607fc0de45d3810e0d9a214c09d00f210a21eec66d09cd0c561ee898916ad0c4e1898315037117464de89bf0375173e4388b528b9b3c3c788839f1dee3b6477145cb96a2172640b83328b8f24245a945c581ea2e0c07745c39eb23db22c6cf591ed10bfe7a68f2905fd161e7838f188b073b7c77c457f9dbe3bca2beceb91d9915ee7468ea2893f3a34754449b893e126a2bccdef1c0515de6f78e088aeb12446ec45739b8a37622b8cdc51bbd0ef61de8db485ab0b546c8456b9aee3642254c2d51b1512766bb8d8a85fb0bac2c68f0885d70bac2c38ef485d70bac2c18ee085d70af42bf8ece857b0a4c2548eba85270a4c24e8ea485270a4c15e82eb05fa3952149c2931d1d0af62b582bd0afa386a2b5c4ab0af63812255c4990af237c224cc4910aee376a248c4910aea371a248c3bd0ae636da1dec2f50ae2368217ac2d505ea363216ac2e505aa35e2158c763043212aa14bcb51106e19bc4024173856205ca0b8c56b02e1092e1258d03052e126468d42e584960b942488d0486f70ef41bd44a189420dea2c8c3bd0b21170625085908b7f3dd47c245bd9ee63e122ddcf751f0516e67b98f828b6f3d4c7b245b59ea63d8a2d9cf21060516c67808f148b5f3bfc78a45ad9e023c4a2d5ceff1e2516a676a8eec8b4f3abc76245a59d623b122d1ceb11d8d168617c8e9884df383c137459f9c2209ba2cecde71bf5166e6f28dfa8b33379c6fe45979b7a374207cc0f91b59165607c8daa849716541258cde8b2b336c67942d39fae0b4a17dcfd505a50bce7eb8fda85c73f547ed40c5818a365215cc0c51b2503e606280f91b2d09a615c8d7a818b165417182fb05e603141348d428b2b0ae46bf4593857235f2169cfd905a50dde7e5837686f73eec1bd45919f720dea267cfb7099d163e7da84ce877b3e441de44a19f1e0ef2247cf8b09410fee7c4848e86073cbc18143019e5a0c021dacf2b076a0fec79b43b5876a3d0a2c6cef10b0f3b742c1cecb0aff3adc254cea1093b0a4c74542f99cb60be217bce5905ed0bb672b82ec8937394c175429385fa126c24e8e510526398224ec49d1cdd126e24d8e7c84df388413742d79c3e0b5a160ce1d0581127e70c82bc85fb15f417e849f1c2e12a4713449f893e38d22bece010af737b42bccdd70aef370c2bacdb30ae736742b8cd8905eb0b546ba42e59a320a5a16ac4990ae20bd41728d3b1a2e0b522b8cd651acd1266680849199b633ba0f6cc6f03d90c1663681ec85a70c1416984911fc90b4e1698fec860b0c1424c84911fc512661698fea877b0ef47d284991f350ef61de8fae894312847d184991f3112861de8fac891f))) (q (ReplayFast.packedGroup 6 0x1f7e7bb8f7914661f7a45cceb31d6a03ec3744815902a20745b348b7800a0732138c27704e22d92458ceb3084a3ad2455c4e3114b012c1a1477d8dbe1482382c77d0e09228e232853909ed227e57a87d50f89173e70a82991c2503162e780c5113a363a062c0c51b4d22766cc8d9b1b0e2eb46c247df9eee1f7c7bc489b96b21b2c437889789ea308420e46a588ca2b641b542418d4a1aac0e640a7847e029c1204895810e0a4411f8baf0479223e05c8366861306e431283088183030411c488d8cda19bc0dd488b80960fbc1a14849840207f45b2405980b2017442480bc91133bec7b78f0f10ae1ffa443cd730ad62d346d18da50d72361424e4881969e17ec440457f876a0de67858f0d09663bbc2bf405192c60de2027c051009e2d2a442c25304b522065a788410445083e103820f064521fe6f482831bd521f6232823e8b3b2b9410b45998b3a16646f48deb1bc22edc6ea487985ce21de1f3838a90e319b433782368eb73acc75a891116a50c0e18185b685db0c0c3ad42c185820bb215cc2b91b4d173e0628da88b6f173c2db42f98b9e3d8217bc2f709020be474d486185ee3a5a42fc2f71d291d6678f875889d72a4c2758b4e8db7110436d46f9802a1be22b2c13f0ac91bee54989c10df5174e5ab854d0ba517fe2ff8b4c8cfb229c33e42cd85960b322acc55916a121763c0863507b918660cf86188dfb050437e47df892e1f7a2a4c54916ad216e31e8b52864f1dfc193456b8b2615aa42ccad916b5215e78e875890ab17ec1ff46db83761b6c3bd88528df310ac37c463b96b6245c56f877d0c75214e361852090a327045ad44fb95da13ea427c421084606e237ec13102561dec37e484b969604645bd811a8bfb1e143ad41b385ea1d8c1ef86b91b09014602885fd169d05c60b881b29093013402a824285670b4415947579e160ed63ab8f1b0769211e42284cc842736641098d9a80bb0174031824280b3016402f8242902320cc40848458f161e240dd48438042007c099483f96b23d547ad8f710b7e17041bb87110762163c39e848e907720cc5a5429596a20a5441cc4e11806155a417ceb306b63ad22b2c44110ce1592415ceb51d660d5a413ceb3178e3ad22c3c58705fd20965a8882390620cca410c4111ed63d5c7ad481f938a298240dc8a1080a29aa407c7c717da1f12406c0d30379016e11f805b0489202e6ea84b91bba37ca172cced05c9072e01b81ff039510661398418882f0f5c064841690132d6c2b082290655201e6f48deb09621f9c5b344a79bf2129c6ea8ddc900b0d245de834690071b7434681cc879f3ddc7bc8483079d030605f80c103711f7e24a81bd14621f7a400cf0f1efe3c747b787590fff173c7af436996ae0b3c1b4411582262e3c08a47fd82d613d21c6c38f177a0e32168c2d116a50da65ab836f17060da23fdc0bb03791fe641987c08fef027c1c740418082045a3f9c78315be2b3a3f7c78d16022b3a3f5c1db075206f23f1c161047d1f7e0ed81cc8fb722042b247bf969e07cc5bd81f48f7b056c3ddc291047d039e1ac8b6480670a6411f402b806600ac0f940db81b6039c5b247b996a20964380c78d099917465ac81bb0ba21c022e5c5cb16a11ece4d887b28b9720c42e5433d853a014c08941a582ae069419e47b395fe0cec56747af87ae194a0c0c5430302069e0d381cc8f532d2c0908095023108666cc8d9b043208840de408b847e022c12147a5824a049c5b240d781ae06f204ec09d04711e4e02f805904790b9612582e50e0633f23c8c53f06cd12a60f181cc877b19e46c281ed19da12a45a783df0e1a0ef2134c6791b0e2d3c5a68d730d7209a46c78da28f0f12f432c44a1897a12823c2c6730b650bfe389867305fd0fee25e83fa876b19cc1da45938cf2164a24dc48109350bb624082ec895719e40f684ab1c110bde24082f68b4312042d042b98cf20ae23b9c67904d10b560f6867905a9031633c80c4852719e424081ed052515d633c81ed0ae9126633c81ed09310bae0f684810cf20baa15ec1ed0cf2120415e8ecc8edb07b433c84a88ed307b433c84ab1c051d8e33c81ed07790bd633c81ed05e90b9633c81ed05c9092e33c81ed0495124633c81ed0922377a2cbc0f90b2d170625e85c086f712f41bd4591897a1642247c4bd091d16de38985b68eb71c4c2da47598ce60c02181c6731e460c0a3abc7131e9d173e3898f5085a3173c1688b5681eb048c01b80f48eab2d4414b883703761d4633684cc8383070401981c6858f0b1c5a8454b85de0e2a079c0f316f203c22a4c54b181215223a7c91b123a06ea3a6c0b903790eae6f482871bd50e8e1d183ab16c91d2e1eb83c88e932d6c2b1838486db2d5c1eb836c8e8f2d5c76d839f06091d0e5a8878d16a21d0641988048e7b10447bf473b83da19e417a83df077a13646c340ef81de2e04079473780fe09d412346e58a9a1b9239acb5109c20ccc33783628e673a7c761872f9d4e1cb67438e908e4b1c4c3398f5716b23a7c7498ea71d863b4c7738efb1e1e3c741808f511ebe1c747ad8f4f076a3c6c7858ef71dc63b44390cebf1d0e15ea38ec4bd1ee21b9c2df8591091e1c6e1bb858f07621c4238cc7c317fe1f0238bc78916a11c3e4508a668b2b29dc53540f98cf2165438b8d850e2a1c3c07c4717857203e238ac6b91ae1) (q (ReplayFast.packedGroup 6 0x15b46cd44c79a2a344c50d813287630dec1fd8377099e0bcc1d882d288c70fe44fb445d96b2118c5cd845c853719ec378421b898e14cc1ec829b043500c6211884f0cf600c2540c77914fb22343a04a7587d2134a0aac1bb02aa0ffa536c6110c46073252fc0a1071d29760f188b8855f0abc5a5456d9ae615b45a64a5b94ee237a52cc005048126564ca8b4a9247067c49148f387d623ca52bc2a50225045604f82a50229295624a846294a73dbc38e85bf1eb63d5c20889a894a3215c3ff871c949f0fac4744a4b85f23dba4cdc84f123d235e17e8ee30b9a3ddc7bc8ef710ae125c51987ff0fd6235c38e477b8ef6266a524c5550655291e5a78d870d721262522cd73169a2d3c6c386b9141904f668a813d1a25290e51e80c3107522ee4a288ba947f146c283823e92df25bc5a54a3d81961332518cb5b0abe08ca2b6c3df036615b46cc44a99c16233a1d7c3af095128be215880891fb05a447e4a2d87d60f2a515cda3129928a65328c2314c1148e29f852285630ac46cd43dd81120f7250ecebd12a10abe15282ae9437078c1204a1796b62c041af8468942b08a42b183b285430a843004a0f8ee603144a78dcf094e372c1728a0d893a0f7a501c30f0de1280611589fd845a06e24fdc05500c60e324fcc03909f927de04d838a93eb08b433d48dd94ee23724f9c99f1ef127a61ef8dca917b22f453249e787be15ca4f0c32308d924367598eb50eb624345b349df880a29924edcf031e0a1adc254493992722d6a4ecc3fb13af133c1d8497f9d263a9a254c97f0951275675e89511dc50936126824f07150d4e75983531d691c86390895093a721bc47249d18e22001440149459b9625124e7c2c11b96381c4a2cdd5101637744a249cd9dee1d5a236c393071e0b8423649c995b22b3a4dece07058126e61ef8dcb1bb9035e1c988c901ad26b6173838a9357106412449a99efe1c6e247871a8767271c4e083b2934f0b9c1624595935e1652347c84f0d1d2696066809b0225267e24a8497037911d64d78474933b26bc54884748b1b3b9477b83790b1a3c2a4cdc6df10a5266604a884a932f0a8c14e46d3932e2d6235dc6bb0da61482491c22f1245265e57786288e0b2b7c3824995813e04524c8c88d131d21760dd864b8c9621724c7c837058e3004270498d90de29dc577841c93173a1c14942bd857a2d624c1c9c115fe1fca4c0c57b0af925f643187da85ff0bfc5ac4587822a2d2a175cb510f06155a0f6c1ed05d63bbc259858692f705840a9496f8f4a05424abcd85169e1db44ab496980c206f24b1c6b7037a258678183a91e09256e115867892af0f7c38681b28e433a7c7498ea70e4108764cd821c8fd73c0c78286b70fd6103a490cb5910da2402388cde9125e37aa33cc15b02a5163e0ef81cc85ff05a417f458d873e3b62251cf671ed61632240c58f07610bfe2328ad908b50bf649887108367248425181b283db3b2425189210b9e0bfc24081ed0cf20bf478c483f926220fa38ec9310e391c964988ec90e490ef6251892107791cee49084a30e75255649887868afb3b242be44ab8946248425545a99d9216a24a9cec907710b5625182d48aeb128c49085748933128c490849885d73b2449084a30b9e0baa3b6c4a30ed91da625189210ed11d8e25189210ec50bd625182f48497128c12543df92420f7a248c921094612422cbc9210b2d03e649080f91b7a374a1bbc93106ed0ec649883b092a33b24768494f924236ea4a6c9211b71252e7648ed28a5b2d6c29685550a511f465ad8529176613ba32bc7d10cad25260ae8152857b05a429d845a8527248476484a3052615f449982bc8e3724c42c8871a928f0f546ea49459bea37042b9494194f2298a49fcad9010e2d5a49ec92109461db41ef87150ec524ee13f8b648aef15dc16049399382137249bc17b08f922fe0b088be926b29dc4db8a6287ef0fdc16f444f889e114c1b34933904e3a7a498cfc5161a3f1a253cde3094d083e5ad89c109ed082e105820f021924be1438283037924ae18780cb124b0f0c1f3492382ba1782490cdaf0f1e36c248fcb5b0a7213ba3c7c78f16a124465ad856311c5171e75985c71d69243e214884e91c72d6c471856891af3c2c46b490985ce06e2481c7ff1edd0e1e5ad8563070d24065ac8a2309fd15e62bc849a81d700ec07548ff87222e341c948fd8a76091247dc16905221cda47cc3cb178a0f221e3c3ef01860f1a47bc3ef11e7030c1e548f189462d2c67f870305e923be3a78b5685cb0b9425148ed9b96377445d48eb90be3aaa343cb5909821a1a474c0c30791239e45388a9037523965ac8a7709fd238e5e5844c91c31dfc3c081ba91bf2a4c46ec9af14cd12a61d489790951236e01c853c91b3048c2e247d9858237cc70345478a8e073229ac7d90a69235e1da8f5a91a7057422d42c18b9e0b0224dc5cf0935233e2e782d68b3f173c2cf48cd8b9e09ba149c5cf05250af62e782bc895312a40de42dd85ba0b12465c9c1152229aa2e2c0370b8923261c980570715231e116809b00e51c467718efd0b6217f42dc85c106ee1c441d8858f091e3dfc7b787ff10ae231678785cd118712cc777469f9bee129c25c869e91832d2c0258150917f153411f48bd880a27444e3845a8ee336643b88d9a91770f546f9458d9ef63df42088f570b19) (ReplayFast.packedGroup 6 0xa64078434f869e09c25cdc08101e5234e4698b5895f32d2c0908af8973301ec07940c1813603025cbc2590f8122961fc88a4972b20cc38c40f581ea06f2251c291083201640b1840687633d9c7ae8f6b09463e041d84907984e298a131c907120a098a367c593169e361c6c786ce972737246f1869e9313032c1e1433d93122d4a023cb4b0372033c023833c971f101453f81c696f30f9c52bc2ef1191274e4e98b5894370c3c49a8b528a8b15145bc449185ca164c6c78a2b1b96124450d849891db23b453e4999969604844cc40999696026452b41c5838a2d32343c0790f75104e16785d484332d2c67f87030ed908565ac8413084e1a1a108c359042908266cc8d9b04322d3426c8b4f04220822345c0a10d16044a4a3cb4b00961ee41fc829c8e171c2c5a642a383fe010c1f6412d9696109c23f803f054604b414e457799da2d2c67f87030935126617285931b1e28ac24e83df1176370424c84ab128e15da5c6c87f14b10d5618583548d831b045ac49078cce241c131435586aa24e25c5cb4300b11eee0b487ba8d771aec1a780e696d316245b446e982c2101a1aec35d0dd12e2618e877c9397272c2904a859696012c542829c970f0d1c05983428e7f096439f4b85845237524dfc9530b5511e623c8f6686ab1624378427f906626fa0f8c41906aa09c2073cde91bd607c4388827f06aa039a4dfc78b09990a9e15383f685f718e417d46c195de1b0244dc84515690c9e36f83268d832d64543889a84bf0f9c025809f054a033c08f40e981d21b0202cc41900b206f212ac25504be0912360c0e504790cde5ac8a870d8226fc19b4209841206f25c1cb6504e20a341214b81811a08f25bdca8502252de6142823c96ef038c0454b7587023dea42ec31110b92dce3bc8b7190660f42334c66916a51cfe371873f04b52dbe40b8032850b0a1414081bc8c3308ac30c46cf8d9e0d6e38a8a2a86af2d2c025835b06ae265a4cacb4b00960a944ca4b6d902a20a641483328f871f0c60187c496d708b40394b698616196a5b1c8451349016603f8058826f04dc0354acb9dca3d542c68ef7076a3c4442b82ed15952d86114856306550a8650f8a2105410fde2ae83f68d9f15ac51586cf12992d7e18e87da96bb2d2c03b8ab092f72d640b38407014a11820d5c1ab045605fc4bd4b55816202dc1a24b4782da1df25a1c273168526565a583f913292a7e777858d0b9a0ed43ac8a9e9687059c2034b418f06205c54544f389e630a427848ed948a23b259fcdf314f92cee4548a7495472a8c5ac4b3987a22cde3d08606966b271c5304a498a62292255fcb0b157d2cce02d81bc96631e945b282a3023d2cb605086069657193c3e34b2580ba06f2591cb5b0f1a2c041074b1d99da23c258dcabd09a52c5e00d8019003a1ad258acec115992c4e5ad84150abe0caa588c49b0aea12e42bc4b0f90de0af245ec8bd14c1269e18389a696131a341d582b095fb0f4c1f183c895f722e40ef88b085570c643b382aa85ff2b6417f470b85221c2a267c3eb018623e2179cb4b19fa133a169c2f305a52be604a811a95e316e477189551dfa20022a8c6350aa12bb6785875895d721847554a5d94ba22c22b7c2310add17e62fc8b4e8fef158c3fb45f9837617e4418822285f71de432b87b685c70b8c17d480b901626f23b0cd150482344a3afc75f0ec22d9a4adc6e312b52b9e2328aba95cb092c24e4ae19d82253a4ddc53f010e090a35ec9bb0f121af4368852095bb3a1c252457f8b0615fa56ac10d071d22ee6e08dc90ae222ea4b9cefd1e1d1c1e3838a1c894b127c50e8951094a3a7c2bd493b88ca14e42a44809882a14ec404449b9b8212642bc894709351aee6f48deb03e224ea158c2b11b31151e065878f0e8106a64b881a912e606b42a340c180260054060459f938a1dfc35d42f78b3e0bda569c8cd05ed2b462cf85a086ef23342d042f386ee0bca171c37705c52b364a585a89503252c774494f92963b9a15cc2b9129d0316062894e94fb3834467494d9b4a25324cdc99b16b5269653e8b5093232a045a8498f93222d42491c9a51695148e2918b5a8df3263c5a84565825e1592008c0110df112ee20981a3098212ea48dc4231245086e2c0821a8ef726d43bd40bf817e231a33ec91b0cf90efe3c489b50dbe0efa0b7c16b02dd0ade02782b68b1b16343a348ed91da2512565c7ff107d2b260b5877c958f00dc09181ff007e01aa264c3d709912b165a785f90cbf20c432f499796961e944cb8b649587239c53243618f161934418836080832d2c0918040957f1b7c55a4abb845a01e411f4a599a2a344c52c8132957305ac29e483b818620ec1e84ab780f200ca55ac64f0ff11bb658586df0dd92ace5ad822915490b6e29d84ee858b0b6c1624ab1862e0a723b4c1a1033e06e224dc769093527ce4f98f76955f2c2c4188a94955720c4554c77909992a9e6f98576895712ac160453d96b229dc437841c8a0b14f460b8504954b14ec42784ee8fa3213c3e84aa3909e0af2550c3df0ae12a7e3ff8f5b1ede3dac7bf8f7b0763123c1d84a9b935e2d6254bcb0b0c9e210454ac6e10e3107160e38b79038909a6134894c951b00e442d4887910e2532545c33317ce155a4a8cebf12a12a1612c833295070c5c4254a1b897237ca2b6cb4f1b0e1ae414944cf87be)))) (q (q (ReplayFast.packedGroup 6 0xcf45274c3d8b060de254ecb4f153a17e261dc9c1169e2d7a157cb4b00960aba5afc4d716a5174653b85d0910322045a7433b82820cec5af4bf19db62d5c2c18bf0973318945cc4c398c721f4c4af85528c231de44198610986f1ae45a7495186a20d3226fca1d12a224cc2bd44018802137c16f4c358af227465ed877113a1308627182ac975f146c5014487890e298c18782ac96272d6c29d8b1296c32d2c1f58a4313312cae18783ca948b3a7c522425b975e096a55cc1dd1d0e217a522c8611d561cca4d4c7ff1351273e29d8b6092cb0d441a742ad87ce0ab24abcb03165502ce44580b3068d0ba61f782e8910f2d3c6c284d918451b6e5c984a887c329dc43283e08c33119429f8b228b47255c2b943f789d20fda216cab9169d0ef64b28f0285e710b430c41dd8b4616944998eaa836735cc1de8b4b19fa092c44389cf03ba0ef467e824b110e273c5a88a4503662d2c41b878f099907766e082291b9237fc6ea8ddd137a37cc36e887f14b233b439d41b3877a33f41258d73110e273c5228b4d18422d4467682f3093a36140d98d131696032c336866f0cc6280400186db16b230d407080e303ba269a61ac30718630f9c1e541dd90862d3416481330baa05940e185d703ba110c11a8500970b37dc5c28de0877b30c467f824b110e0ef46188cff0496221c4e78d73169a1ae458e83de877b33fc4e78703077930ce1f780c31855098612e8261022530c63c782e5110e273c5228b51106e2a4c5b484cd16a60a5c2698c2f8cda0fa24d6c9ad0371220654e8880985b0b9424e4c2b8cf60f0a614c04b07de161a613c095023d30965ac886b144620f2058c0b101720e4a611cd8f14553086116851700e20a6a60fcdff095120f641e8b58939f08a46ff89ce968f19ec5d44325864a2d1a011c021004600745ac853917d90a9e2c282a6912f0c2c5a985c59382135a09ac89716b104360868323051e04d42e24c1d96a220dc1e84b7196a22dc260dcde11bed1ff63fe8b5898170c2c6054c1991ce24d22c7c7710b1d3056232893f06cd29a653c8a688ffb05ac3fe8c250a39136e27584db14d12ae60bc81fb16fd0ba617488aa832320cc3278190848f05f430b42438486091c2328ab898170c3c6054c1389d20b7a582ce9f1172169a41ec4ff17d6147210ecb05107a2a3c10e4bfd97fa2d6a442c4eb110925964b28f0493c30f9c4f04c119526298242ac855169d22fe40b8087117d2ef65a781ff1779303e3c68ab4981b0b2c4d342c585920b1216ec2c905b91f8e29d87e2981723745a9451593ee14540604a5589d62a44402499f96b214e44cf8a55067205940de4a5596b20b3c52a4c0996962da21cecb5701020e72603c2e5148926a67b785bb13512ede1cc8bb7064530162138a2711c905860b08017140214ec02d48479062211a0c5c7c903161f0223fcb59082a11fc2304917922e1ebc5ab4a1393862f7a441cb0b1106284a5bfcb4f03ea2dfc0fb45c996a220cc3bc85c88b1f1b142c7820891df022404388ef09cd20463c688108107020c0f74c0193822ffe5498a6897fb26dc5fe4a95961a2a525fecadb09e12e6e1eb8b9a807f00fc0a84bfb8616249204ec09d03712fe6232850709ed2fde1fc82ef115527c64f88f6697eb27045488a6097e71a2c3e24bf1873e3c2a5d9c25917652fbe3c787830dc927265818917136e27225f6cb59082a2f1e5ac81bd084e2f1a587c2d1161d08de11b868497370c5c5cd81bc8dcb0a443724be98ac611b25d5cb4d02ca07ec0e2495785ca255a39dc73b03662d3216dc2db16b52aa60a581470e061d845a547638a5e1b7c419839685730ae46cc80c50ee635cc6b88bab1b350ad601c82b4895720cc554449189561d8c2484b8982562e225bac76316e92d7e09f8b5e9077032c41d49cb8f2a272a151c2a3169d2f861858a1a96832d045a8427f84fe2d425b0cb6116b529265248b5a835710b40d5438387062d6a555caab16a12f7e48a897c9307245c4c144f196b613dc60f84f097672ecc5a8468b84b21a2a41cc83916a1198e186866297bb2a2c5a8480990122d6a325c9190c952f6e00e801904112f66011801f04112f5e5ac89348c3f2a2430f4bd588ca2b6c49f87bc97a70c8c47f40a388c2028c0e3402d869a00b41a145d78bae2d32244cb0d09112b7656e8b52979b2b8c5748b6692db13ac534405980b22d5a4abc95712d90d2e1a58b7f069913ce2798b5a80b314fc1148b57010e0d9c1b5808b017201625e5c16b0d8609125e4c30b17510a2e20d828a941b2d5c04385d306ce03ae5ac89b7141900ae01580ea978f0b3c22e4bc385a20d9a5dfc27303f614020e0c78315b613da051c1c101452ef6021831e977700e4077488f911e0daa5dccb510f1a290c7c3891716ae23e61eb83e711f11b465ab83d700f60d9a338c6d10ce12ede497816304792ed6114827104892ece2708c0109991c2e5a6829102d21c2c5d281be920f241c532473f8e7e2ebe5d281ee975b271c20d870f95221c3a1cec39d06d52ea61eb88f6928326dc4a046cf8d9e221a2b7c07b0add2e9e33387790c0d2e8677e85b10bfa16e42e082d30902123c7bf8f6f0ffe215c5cfc39f1e1d2836232853f09ed25b66c28b4f169a35c426c8a0c92cb25944b68b6696eb12444de45c3875608221d8c9d70762170c5ba83fa973b) (q (ReplayFast.packedGroup 6 0x8462688210855f1d3c3f9427185221e9c3d5824902d217445ac425f82ea0c8a123c0870f7906860eb8abf0dbe1a9c4d64199819600cc5a58b5303da01dc336866f063a2c0437887af0ca624ac1868b5707b20f4c11b8b4d033200cc5a581ed0cda19bc0658b53125608dc5a687af16ae1bc41868307063a2c040d08033169619bc06587af16ae1e345f38b010e9e1b7c1cb8b6a83431fbc3f9846500f228043dd8bd683330a6c0eb819f0e9e08ac3f787f317ae11943de884f02ba0a4434780e50a5607242ae8848816f00cc5a58b5303da01dc336866f033208dc5a6825f00662d2c12383d716ae0f6c03b81ed0cda19bc0cc8b53046e2d34331831d0ac60f9c5f3851b0a32141c1db8271085206e400189a705ce22345fa8a750e6a0b441a58a63126a13ac14c80b7080a2d6401681a115be260c2cf88ff11921c240de842502ca236c2eb425f8de2097c48d8bd6848f032c0198b4b0cda19bc03b81ed03322d4c11b8b4d07ce194c1e5851b0a32091a138c5190a3600cc5a581ed0cda19bc0cc8b53046e2d3403b81d7033e246c2f0888d026b2d640b5886517aa29dc09a4247848e097e214867a83db162437a41998066032c5a5866d0cde0f9c03b8be7061e2ebc37884af0b12146428385850b022d5c5a9843911ce229c0eb879514ea1cd4275829903da00cc5a58be701960f9c18786f10b1219b41e58b5311ce229c39a82990cde29d42758439095e2d5c1e985810b0a141c28c8baf00ee198c12f8b410e4e0cdc4e588fd0dc610a4138861b05ce25440cc425f80ee00cc5a5866317ce032c1f3830f0de219b45a988e7114e1cd414c879503ae12bc5ab8507175e158c337831d0efa05ac12f877b13922f2c55d82571359097e0198b4b0cda0c3c378858907ce032c1e58b5311ce1e54337831d0efa10e403b88a714ea13ac5f3873503ae16042c28507175e2d640b5866305322d4c1e983e708521ec40dc841311f62d0c5da82e7008625440de41ed969a2d0419b8429034206e4024834706860b845c5835903e205b45c441a187ce269c17382c9033300b45c540b393de278a03bc033169619b4337831d169e225c378858916bd00ce0198bfb188a066461d833b16ae0e4c7ab8b5919da0b942c980c501f2032c4e08b5f0d9e373c2cc8d871d0e3c5c76c804b0e060fe47c3878d1602075c4468cff055e266449e89451b96129c5688a7d1572254c03b80cb03ae22341578b5908460b943678d871d0e2d4c78b804b0e060fe47c3878d14fe1a1426d8487061e280c5d788e7068e02cc7b38a2d0b0a16040c383db1bfe12446b8819f0c2e144c5ae4077969a35cc03b819f04361ae41578dd519fe108c74f851b0b0a37fc4a48b11137a1b8c0bf81750e4215ec5228f6711723b8c4a7857d1dfa160c2d88f1106f217f442b83b50ffe3d6c7b78f6b0b7e1b9c247837b05a6275c1fd8f7b1eee3de424187df092614540c5407795fa01dc154855d182501de5ac8b4d02ba067c10d842311a608ac2954033817e2fec622819918760cec5ab839305ca032c4e08b5f0d9e361c7438b531e2e3b64025870307f23e1c3c68b01053619ec28d85070b0a16045fb8a2d1bfe3d9c1ed841314fe1a1426d8343068e02cc17381b90cc635c424886df0a420c9c192816b00ee01fc5b08033151501de1728593018a03e46e7859906ee37045c984a91572254c24e83f900960d0c17380b3068e2fdc7b38703019608241ef88bb137a29144a7807717ce1a0c135825f0f8101de0738dc11eae33b474f8cff055e15dc6ea872113163b8c2c18efd06f216c478883b50bfa215c3ff8f6f0b7e0ec40f68eb501f60a141ab403d868600f41738077034206e2489c2a90aba161416f48d3969a21244cb85e5898a071228ac25912dd144e3718b9684bf00f412f449182ae33b41728593018a03e46e7859906ee3d5c5ac8ed916ae3a7c065888d0e9e239c67f82af13321fcc6ea82091b8215dc2488a0f01ce1c84254898b1dc62ae4522858312a6253c1bc8efd076a16c478885fd10ae1ffc7b785bf076207b475a80fb0b8e2974459891313e6051c2068a9e882719ec5a6866303720b9c1a184eb09a50e4e5a9804b07f2270456c87ef123a2c6c60c84eb17c2075c1df8343169a0b9c05f866303710cee5fd8c3b03320fe44e080cb17521ebc5a9830f0a361464283868501822d345a381d7111a266419d8c1917aa06243f7433b85fe101453142ff969a2d640ae819f11a6104c0e24199827e05045fd89c101962d4c47383f108121a142028b4d05fe0b440cc88630fde119462b42ff988a312c0258c4709d60fe45fd89c116a604fc0a088e70d0a0fc4202840916b2314c1a28343025e0cec5a680031602032c1868c5103361fbc232851501a60da45aa83930a260bfa28acb4d16b2012c28a87f3017e1c2c0b48291140200c401b805b18a914565a683f916ae14541eb8b470bca313a628c67d16ae14e41b48c5098af2d5c5d487af0da21464469867a98ab25ec0de4c5381960bc4170867d18a32d5c5a687af07ae146c2f280c1168e313e0cf815d03893136052840698972fec61d4c47827e05046238c4991ce2d4a623cbfb138229821d8cb591eae3d6c373848f06f60ec4169436986d22d5a622cbfb188710e45fa439997560c5a1b4c39906d131061f5874a97f716240658bfa987f) (ReplayFast.packedGroup 6 0x12d64e384b514c10cb6202832d16a52196234803d159d211e41789808e5f14ec5c5457b8e5e15ea400c8010e3520461ea87d8901f17f442b89a88ffb370434047f39eae2d643b18583076a3c447ad8a508fdf12cc7778ef68f8b021c3c847bd969a13045d54795848e37045c947899d22144a3c0cb5b078617c44fa82da8a97013c2a5426d84ce09b408941cb852205a426081a303951dfe0dd877c89772d2c1f58a8286270c4c25d45d38ba62d5a3b5ce93093d1d8e61e8bf08e9f02945c0473f882e0ba20ccc7c7101e06643e2473b8abe295a39ac8b116a51c7e58a83490ae11c0617288871ae51bee57289e68b2736142c946db8b1e279a367cae10af60d264998ea6868b0d245e0834480832d2c1f780408d4f1c2c5ac468585222d3434242e9885206e200bc017002a19ec174403f9696048c01f40fd861e03f2172c2e51456253444e8c2c826f175409b81bc84b7096c5a746618ef2172a26ec58914d112de0d484dd0d4e1b3c1f38259169e2d4425b84ad1602300c41986db16a22d5c2c48b5b0f1a27045fc86608db7290c5a5804b16b91b3e5ab8b510d0f1e3434346a789ba2d5c0d48b510df6229c45483630d0e2d4441b868f97922d2a343ca3d11f113760d48b511382162426e4681954219fe3ec85050bf30f542fc45d387ae174a33eca2b0e2a092a337c2f914a620fa283c3e7003a0b845e943f193ce1c5424341a9835229fc4e08a6311520c3c1f8835f16a2290c5ab837387ce12ba0d4ca7f1382298c45483f1061e30045a781a906e629fc4e08a6311520fc41878c01169e136c170888b0cde2d2a0d4cb5106c6270450b85d10cde141c28d803304b22d2c52188f716a206a43a18b4b016e2302337cb51142e20cc2e84661810e0f5c44743a78a9a22521d0c5d507420e9c424454b80960ffa231c55f05de118a291c55f0a950aae4ae875f05550d665ad855f0a4507c60f8835908310d3e2548ab883e30d3c0f8461b82fe11ec4fb81b88bf337544f345e190621f0229aca250ed614d22ebc3d3132d17465a880330e01167e6ee8b3e8497092c515894d113a2b922c9c2711b1e25344438d7315c9136621289e91ae6136461b8d70855f165c15742c3893a132c2cc8247058515f613882d48af73b0c4a745739d862a022b8cec3159915ae7608a808a5721840ee452190c23ab228ac85f03b9144e42f8eac8a1f37d453e45059bea26f215cc2b91b9913a615c8dce81f30ae407c40c5818a3732265c0c51b9d127606280f889231cec2b844878e7615ca212c73b1b950b96172856a88270b942c9424b849615aa178ca8705e1090e25f824287f7043c47743e1802a2e621efc78b0f1217e21e5c84716a1068654981a087630ff4489439798522d2a153c4e9054d0e4e549888486f70a6445f41c183822d6a1a1cad918290cee2b18a94866f191c61c432787c22d4a0b0c00f02c10c964538a12863b1e043bf88e685e31b2c300886f15de278a0edca7f120d01a66ff8d870572375403482e515a61b3c0ed425384d2361c15c825285d721c440842379b0e0ae41348dcf046e375412382e511da0bda164cd87057209a411b8dff15a612a4129cc0704a504561f58114855f166415742c389522b4a157c6db15a5076e0ed84a884e3092c2c942539b9e372c25342479baa12e460d423781f2373c2cc41db9b9e378434f40d58572370407c8dcd0b3101a66ea80f90b36166425c8dc11b9900f611b803d1811011e05d80a2807b310c5a88b53048e08dc5a583eb03b62af4560891d163613ac12984d703422d3c01e81d700d201b4161817511ce30645de8a63080a011c5b081bc808f0b8406a8344807b2d3c5a583eb124619ec45282e7008e033c01e829c848f2b0412c8b510066133211cc29917b908de5a8803315821d02105ca910b2907be2be8b110af507ae06f829c83b72d345a9891d15822af40f6868514fe0c3c5018baf11ce076c5a883e714860f2c5a88a430a0e2e24019816b099a155c3a18b6f04b2037c46041db98022d3a0d4c81705d502665a583ef0131068612984eb169e07bc5d2888483332d3c12c86e30e7d065e48d867a832708a45a14153810e14fc09ac22b0f790436473868481fb1a145a940b7862e037c5bb40999696012c04c400d802a0034500868681070c3c5d4407b8a0a2d4a03bc0ff01fa020c18b40339602032c0198b4b0cde19b45f3831d03da2d4c05b878d0332146c283807700f6141c28d878d063a08dc2e48333156e2b24473407b969a01ec3c680790ec501ee44688e7021a0abc5ab823900f602843e387d704e10436283851b00f22dac1488a3f0f760e5c5ac8865145229dc4f787fc80ef0664283850f0a3600cc5a580b70f1a032c5a981ed07ce01dc336866f063a2f9c580810d061e228447388a7182e0f2c25786df034229d439a84cb07b62d5c3be87c103161f24331804909d62a3c14c819702d61e6c34086750cfe064c5a68347048a2074391871f084a1f9c5b381a903d504360198b4b033216042c285070a1e146428d80b70f1a032c5a981ed07ce01dc336866f063a2f9c5808237169a198c0d0888d000606e4086878d00062f7c33e81b905e2067c33c8661071504360cf8b57048e04d4371815304162d340cf806502ea0714191810d080a076c2628c2514d9054e6078a5f0f8104d64a4813502a5))) (q (ReplayFast.packedGroup 6 0x1a0c59b43f78042007c00c80c3173507867438ed9117e3a4438281e10e0d097e26b86f9052e30ba0a8c58507ed042e085855515a903066b98cff049637fc0608151169a1ae45a98e8719da2c744f4880b085a01dc5ad815116ae14e45a68b4b0842198c1eb825e885b2d5c1cf8eef1db635cc3b98cff0496132c12384a9117e3bec78782c31572254c2d58f5505da2d645a580770e0637545a686b91f663e1c4d784d71b0e2c4439087470eb21ffc41f8f17076905466b9877319fe092c6ff82c30996091c25480c115723a7c5a58dd5169a1ae403b8fb31f0e3bbc6768b1d0e0627a44058aeb02a22d647aa89af08222bbc5a984d713a6361c5888f17101e3d9c4f88c0b17ed05460608d7319fe092c6ff8b4d0d722c744f4880b19da1de403b8b5b1f0e2d4c3318f1702a2135c41883330f420a243038b0d01420ecc43c8a0082a32d2c02583f901862be45a68b5b0436198c6b9877319fe092c16184cb048e12a455c8e9f15d63a1c748871f16a61c0c6ea86b91f663bbc6c3815116223d9c390849f1df616bc2e68857060619bc1da858d130203ec2e3898914ba195c4ed853b017e3c2c216872d1ded05461fc84e30abe118c37f80170762186c1d08150885b2d6c500884f03720cac30b8b0d0dc62fcc0c541e19d0e2d4c4508b4d1dde3b6445f8efb0b5e17f41488b17085a2002060ca9116962d3403b8b5b01822d5c21c866307ae2d4c2ca8b590a72108412f40c19ae61dcc67f824b0996091c6ff84a905862d3435c8b1d13d2202c2958b4b0e0633b4548882707f2012c3bc8dd500ee3ecc5ad8f8701862be43928b591eae2d4c74388a11d22148458a8f1703c22c342af8f6714c20cb44e386cf16b20fe429c874b05fe14340608b468d9f3b64367870515ba1cfe58888d71b0d07864138d730ee633fc12584cb048e37fc25482c3169a1ae458e89e9101614ac03b8b5b0ef22d2c02583f901862be43928b591d0e3a442908b1516a622847ab8a911f663e1c22c8a6114ca0cb44e38a7b14e21cfc0cf88291b0e20c437081e106660e5c49180a10ed22d1c2f08607113e0b9c4d38b070f3e199c3ce848b08be0b444ba846e90533c5c5a686b91ae633fc1258b1d13d2202c3b984cb048e12a47438e910a422d4c5a5870319da37545888add093e14ec05f86a90e162d1c01b88290e091cfe4e38b531696012c1fc8af900ee1cfc5ad48d790620a243d083329053109c7b3473f96b22d3429d829102d21aa402382bc8e5b3b8c2108ed88e4b26745a942bf935e0afa33cc4c50f49097e50080c3017e213c0dc8b57033e021c148867906d600bc12f47059dde3bec2d785fd1db2235c5ab442d962e2d4c5a686b712c2258c4ed85d5175623d40e1840515190bae4218b1082a31da43df407780ee2d3417540778e0a01dc3c189c10e5a2d640a8819f085a0c1c39f442d80ee1c144ca83e70e490c261eb803710520c1c184415196a6134c27584d7013a0f9c4ca8239054605440fd842d02ca179c5c785870d7f0c3c483415187ae27840a88b0d08d21afa414c3d707ce00dc01682e706111cb638283e700ee26545f087258b0e12aa04ec6630842246c2fb809c8e0b00f45ab4587819612ba25dcb4b018612ea03bc07705d700f45ab82eb16960fe43c189c1102e03f438284b716a50bae40b878310660bac51e80fd06e501de03b803d16ae2d640e0803309562d2c5d48be080ef1e0c03b883317ba17443da8b228a0f3d9c4d44077807a2d5c1cf8eef1db635cc3b98ced05ca132c12384b91baa2d3435c89c116a6135c6c38c2d13d2377459f849d0b360bdc6ff880b0a56254c2d58b4b00961cb4290807688b3204c41441518a0e06f208acbe907460e8203bc115007a2d5c1cf8eef1696030c1f583d716562fd474f8edb0af63bec78789c114c213ac48384051822361c5808dd50e062d3435c8d7319fe1e0c7c388a306d22d4c49a8f5705da01dc5d98dff1e2e2254588872480ef2d2c1f580c315f21754491858702a22d7418b80770ed2059416584589313050c0a2873492df2d6c3c18bfc83832d6c58081c0916f22dc104449f9d0e2b7424f8572843f23bc345821e92a33ad4486826312a125764a988bf0b5a17f4578495195ee06622e5c9e9084a1db46b985cb1b0d25365ec8a58813b189404e49459336031c3d7483b8ef220ea3d9c7790ef61eca2c7ca1d09be171c1a9858f16211bee5a68d710d8a1bea1e7c8bf1df63c3c42b866f0ffe0ed47b78f0b0b7e3bdc38d8ee31efe287441583ce822b04545a547f39dc61fca408caa1102123267718303119124f626f8ee2922715bc5a348f99b1e19f2477cb0b0c4523b6212871513d118fe3e9863f0c0d0a2e18585890515044e5488a74819b2d2c1f7867b019a044a46dca1d0ae5044e022811291a720f42328bc2915718943d741978132065a23bc47711551f465ad85390fa1110653b844114c523264e6866e918b2bac2bd48bf9d22229245dc9e915411ece56d87b2900327cc400480f9d3e3a4c390871f1d4e15cc77d85b1118a203a01ec03d127122c618580fc8e0b26242ab44218842303201ec03d0e09229629086ce900316e4400489d9522207a429cdff0fb107065ad89b1038111ee4da885288ef11dc23d825a912b3ecc0198fb0911f28bc5ad48878b5a3b8c2fe87f39dfa1fca442c9cf16b5) (q (ReplayFast.packedGroup 6 0xbea200c9510c8e1cd202fceb5131222d4459805e8613156c154840085fb234c288423981f626020e0cdd50972167a0d1cf5716b23ecc7728efd1e1e215c3ff871d1eb60ed43b183ad1db1017e300883c807b0c240d18b4100be2d2c01e8b5707ae133a0d1c1a300be2d6437a85890381068e01e8b5706122c0402f8b4d03461e0c3de89c111460bf411c8b1708110bf617e803d085b2d5c1a68b4a88130f5c30e42fd80be2d340d187bd007a0c243c1858908120bf411c8b16881300f45ab805f16962f141eb88f2807b0c2401e42fd96ae0f5c17e861c879f2d2c3818cff04320fc21bcc6db0af100fe5a583eb018626647bb8f7913e61f7c24a8497007e1f4c25d825916590d360618c40863b361c588430980be1bd402f83058b122d6a17ec465164501de36c853480bf017c330807716a6017c4ca82eb902e29fc0d2cbdd063a241a089c6c50ee222da03bc05f102e1bf41f3883b16a629fc0898b5700ee3d5c36589af15de21bc4f18a1f14422d5c3bc883908b20ccc483883511ce0694245855080ef017c03b881710762d4c1f38a7f0226361c7438f1708261de47d9830500be01dc5ad881710762d4c1f38a7f02262d5c3608ed91bfe361c07c8dd50972166c74383771e2e104c6c786b9043628ac2658247095214544a98dff0826132c12384a900be1b0453f881710760f9c3bc80771f662d6c7c38eef17ba0ccc4838a85169633fc5b0825919da0c3c4508123024a012c38181511d3e30844f985cb1ece202c74888bf01823a9c17e85fd079e0bac50e43059ae22d5c3608ed91bfe03e46ea84b90b360ddc53f8f8717ba241c5a58cff19da0c3c450804b0e06092c74f8c21084a132c7b3880b094e3a442548521114a3a9c28a871f0b1e1c12175c98913b5044e25786be80bf2d4c02f8b59135e044c5ab8a7707ce1024483830f115212bc4708a4284bf2d5c04e8b4c8227044c5a941ef8d921d82089c11300be2d644d7877b03de223420441ef80be2d644d781130ef226343d88b7080bf2d34331807700be07865ad890f110904f60ff83a108d9044e4ca805e81833bbc2d785ab1df60e7c76c88be80bf2d4c02f842d19fa35cc0608b4d0d7201dc7d98b59133a3a7c6ff877319da0b94265824709521de412f8d87185a27a44058aeb135e29dc61282c315723d543088dd51f0e3bbc7438e910e3e3a9c05885731df616bc2e682ed1e2e215c56587ff107e0ed43a386d3028a26243b081ee8163375456e82eb0871017e5a9807716b63c5c0608617085a33f46ff8d730ee633b417284cb048e12a4161861110661de46ea8b4d0d723ecc7c38eef04be361c61689e9101614ac02f819f17ba12ac22c8239103219b41f481131d0e134c74f8e91151e2bac753871f02763d9c05886b7108616ac588849f15ba3bec2e68857060619bc1da858d027a2602058c66d07d2134c5478a8909d6044c7c38eef0fbe297450e856b1df616bc2e68857060602c4336866307ce3e1c2c38309061e11047ab85950a0d02c63378b571db20ed41cd830480bf37fc6b98773018233b417284cb048e12a41618b4d0d721de412f8d87185a27a4405852b00ee2d6c1f38f17085a33f46ea8fb31f0e3bbc7438e910a421c7c02f8ed9117e3bec2d780b10d6e210c39d8f0f16223d9c42b8add119102c65a682910182184452e8eef1bfe35cc3b98ced05ca132c12384a905862d3435c877904be361c61689e9101614ac7438e910a421c7c02f8ed9117e3bec2d78b5700ee2d6c1f38f17085a33f46ea8fb31f0e2c5c058899d08723a7c77185cd1dee215c181810b076a19bc7b384e305de157c20a86ff084e11f41c586e302f6028435a8b9501a6281c605834c81632c5c6ff8d730ee60b94265824709520b0c5a686b91b0e30b44f4880b0a563a1c74885210e3e2d5c03b8b5b07ce3c5c7d98f871eae07847b384e305de157c20a842708fa05ec35a80b10a76117209ec5c71312243457a8a6c82770f9c177855f1416281c1c580a11729042e78583791e063c144b0898112f2131c588405f81822d343bc866300ee2d6c419853907ae1084085808102d20a445008249128a1f5c4fd805f161a142c07987c912b61892085cdff1ae6030467682e5169a1ae43bc825f1b0e30b44f4880b1d0e3a441eb807716b614e478b842d19fa18444198fb31f0e042c4ce84391d3e0a4458b813b10de2bbc6ff8d730ee60b94265824709520b0c5a686b9185a27a4405852b1d22148438f8eef073e16ac52e856b1df63c3c42b830314ee26bc2108663162e1b3c4c0858d076a19bc7b384e305de157c20a86ff180a1c1c23e413b8c3a17fc043844e821703045a68617052237fc6b98773018233b417284cb048e12a41618b4d0d721de412f8d87185a27a4405852b1d0e3a44290871f1dde0e7c2d58f171eae17f43088a5d0fbe01dc5ad84210a72086c33183e7085a33f44198dd51f663e1c58b85951ece16e438d8f7f1ede1ffc42b8f0f1df615ac24f8a1d16223a9c68a8d13027a3a7c09d8a9102d2021c5008249128a1f5c2c286070142192408583e91092206c0e2470782f60c8a367c9af0a7237fc6ea8b111a2a344c3558169010e2804300824913c61f5c3d886070cea2dc230bc12b025e26422cac53909c60bbc2af8415178e109c49b4439933a2974383442d818220cc3bc8bdd0956) (ReplayFast.packedGroup 6 0x1c0c061820f1382111c56b8bb907de012c48b88f717922cac0598b531d0e12dc44b861f17ea29845a68d731b0e08dc13482531d3e13ac54786b915ca27a46ee81c10a2a254c6768575154e22fc74886b91eae00f422c80d1077a10042528981110d008e5a98023007e04a40d18589007a260c0288b5905d62d3433181e0834b08e44f941a3804600f44c1812900a206765ac85630452238a094c03d004600fc3bc8833157e2d4c192888d099903fe40c8a7b09f500fe5a9803f132903d6114853b1355015e0ed81bf13bd00fe07a8f671baa33fc138849d0972166c74380571ae6092c265824715a22d2c0f78dff0952145438186b9034a202c74885210e3e01445ac828b1f0e008c01e89831f661de42598f171eae33b40688add093e16b42fe803f00a2015c5a581ef007a008c07f858513062ea418383f716b214e41eb86630096086c0618087017e280407980310cf6292433c82fe807f3b647718efd1e1e215c3ff8f6f0b7e1c6c01f8f7e81eb01445a581ef007a008c5ac898307de030c4cc84150cc6030c14882f3017e2c4c33d81b9046a08ec16e819d01e903fe7438cff16961c0c02b8d73049607bc35c81a51bfe202c7488dd504e2127425c859b0996091c56884a90a2a01445ac828b1f0e008c01e89831f661de406184b31eae1ebc07f80511eae3c5c5a580c30f5e3b646ea8cff04e2127425c859b1d0e015c6b9824b0996091c56881ef1bfe12a428a8953007a008c25987030d72069440588bf0b5a17f4748898302522d2c1848b59082a030c1458f8700960fbc10d8e871e2e2b740d18a4f0a5a08742718b4b0612105402583ef0436030c52786f1133214b457e85d7064221240968688843b175c74f884681ff03fc56e812999da034207fcf671e2e3b6401f895c80af07bc35c8023007a260c7d98e871baa33fc138849d0972166c3bc8b4b01861c0c2598f1700a23d5c5ac881714fe0fbc025805706aa2a145bd8ed91f0e076c0908123025203fc050830f114227cc19b8aaf1d3e29746c38ced1b1e1db433e89e90996129c0e08ad10a2a23ac4a98ae10b5a17f46ff880b1d223a9c50e8ee31dfa3c3c42b87ff0b761c6c7bf8f6f08ee3d9a0f7c023007a260c7d98e871baa33fc138849d0972166c3bc8b4b01861c0c2598f1700a23d5c5a68d71102e29fc37e824b0996091c56883ef0096015c1aa8a8501663b647c381db024204a418788a91142239c19b83111d3e18d452e8ced163a169c4768953038223ac57085ad0bfa23dc6ff83db101618ac74887711d4e034450e89810fe50696676842481672c2c10f402396a601445ac8b57004617245a6809d0165065e3b08a468167008c01e87791066193c30387790f422f7202bc08316d2241a011cb5700a22d645a580c301062ea45b48023032e076c5a6402380a22d5c5a5808316b20fbc02b8b6903b6008c7b38e8701861ebc6ff8cff0ef210e45a686b90e0633b42e5880b1d2209c4265824709523b6c45f84b9093a37542cd83770a2a254c6b98f87175214e478b8f57007a241c20280b3120e10147b386b91f0e1c0c7ab8b5906422a445fa8ac709a63ecc4f989c71742267c771888315ba1b8418e40b381a202cc7d988950a322ecc17f839701362d1a068c03d16161de46ea8dff0e7d02ce76d8b571e2e1c84771803f1741008e5b4802300bf10144834023969a008c5ac84150a720f5c1fa82ff062e017a02bcb4b01862d5c09080811096015c1b6405f87c22d1a028c03d05f611740288b5315de26bc53b832510de22a4470805f02621b0c23d80b3167501a62be8a2a80bf21740d68b4a80a31bdc5a982fb135e01a46128f55007a25bc2048dff19da104c35c8bff1b0e363c51584cb08da06946b98c2d13d2129c254899d1d3e3a1c4758edb05922ae44a9829f0196117445388a911c2156478b80c319fa08745ab83d708223e1c3d9883b1f66206402881ef01a101461668b0b1d6a1d6c02f890d04c6014417e42cd96ea2b847488ea7143a3b8c5d082cd1ecd0bf6510859c80d300f44b7840900d22d5c04e429f88ba2d5c08441a5902e0692068cd151a262aa406882a105f906be15289131752067c0be8393181501a601e877b00d206bc325845d189106be034877b007a2d2c22e81ad861e2d4c45488e7062218d426488f680d300f423687790c9e20cc034815981962ce2034cb5700d20426187837280d31de401e846d0c9e20cc3038b0b0322184417d821d097601a406180cb10762064333899302b213b40e681af035a21ec14f8b5280d32d4c0348409007a11b45ab877916162ad437183d71752302c0d08109010e03ca034ccfd1e2e3b6c676841308121ae401e846d152e361c6c78a2b0996091c17d8b571bfe12a403485c91ae630b44f4880b0a56254c30b87b31f661de432788330c0e2c2c0c886110e6a2ad46ea89af1f0e29dc4ce88dd1d3e282c4f788c51ece3a1c74880b11dc63bf45cf85b110ae0c0c33783b517e22604588876110d61eac3d389e2897726bc53784ab9512299a236cb571696020c22ecb5305f6113e4d78a7714c511064a985ac859b2d5c1eb82f30f8a1ed43d882cd0c4910e66b982e4881310240a5c9af169a29e440b86cb02ee2bbc365881702960bc45a9440985f626bc5a68a79102e2d5c07e8ba9169606945a942fb807a07b44b7414b8296))))) (q (q (q (ReplayFast.packedGroup 6 0x11a46ea8b931bfe3b6c506865115a212a43ec85150f1222fc2e28d8700de2b9433d80cd13ce011412c82a90af2212c3e4876b0b76049c2c384c5020a17f442b84370b460c245d540eb8a9a03aa082c01f0036116c2308105166102163c68163011e2d4c11d8085063b20c42664085861e14d45eb830f0046021c5a5804b02ce1534045823d00fa01bc06687b880df008c0b3808b010a01bc3df8b8f09d60d0211dc08f1696030c1b941638d1e023e78b802310fe021c6e088330f1a078c580808f0cfa270430c808b0e9e3ddc1a8830f112e0c3418388b11b0e09a45a98e87085e28045a682b904762e4c5688dd51bfe24e40b184a90ca23b6c11e85150fb222fc14187c90c0e255c3218eef0e6a0e7c18e86f70d5210145ac8f5717560c241f043518f1a20cc26680cb06e50c2618484b4863b270427d8a6b1d3e282c7b3831c811f20cc3434085810a023a073c6bb06a2039a33fc34b005a203233ec2990665170e0628b931836170c61142cb96ae0b2c2e9408f811e08f233cccfd169637042e087d90eda1b745c643f59b822cfc4e883f485170a2c12984b91b820312236cb4d052200dc23680ee81e301fc09080f0842b2d642a682148cdf2d2c38188f119fe044c5ba80231b09199e5b68b50801b14ec006408d811a3132028c02300a22d3a083cb5707ae034206cc0f7020e0362201c0c311b22d64201853907ee2fb207ac29102d2021c46c80f48cc3271c26b463b92fe18ea323c8c512662b8231dce870aa118ae3bc88228923144424843e1937e0f8210ec44112e60872248c6cd1dde124230ece870b75036606c8b6489230bec0a2829e846f2b8411b429f9dde3b645ab8665053e12444ed4447888e2d2a30bced9117e0bec2ba821c85f73b6445f86cd1db22d5c332829f05f6103a11bc58713aa131411b450b99fe164c6c28b4f0432142c38689b8888f2be422387a88bf33bbc1cf89cc8baf25cc3f782c887e31db41f8455799fa35c457286fb07e333f45a589e7129a0fc21bcc3530b8e155c1bc45cb8fb227442e0423b857208ea2e4c59509d10c7646286cd0aea275477b82c915da0c722e0c8bb0cfd15666ff867e8aaf0d4c07d87108703215c1c044a18d66215c52585fd09410f86332823687030c0c1f042cd882601a426585570e2a00f211bc5fd10ae168a0fec237059a3d9c175838103f90f861f0855916b10c763ab8303046f292c2de823705a608d42c78821063916ee3b5893c8ab33d5c2ce42ab8ab2230c15545a392060b740fe459d859a0bac2be859d05a5167e5ac8f570b3d07f611b858f03f9167e16682eb0afa0b8c2cec20f0b1e0c741c08f670d6512867bd85bd063a12822cbc8db13aa165c262821c8b0f0e7c2ac44a18b0e12841694597873e110210ec5fd10ae087217ecb4f1b0e0bf21f0ca4b0b7a15f416983bd841e10442c742fd8d72126a089cdc107c2044a10ec90305ba08742c782fc85ff104c17f83bc8b2b164c13888f8863b3e0418e421d9efe08722c7cf7f0639161e7c389d88afb3e1c10f42379f0e08da250cf8709410aae2b882aa8aeb254c15545598ae216b201ec03d094d155e4f484a68aa3137c2b945358532155a09ec1fb02790f8629a83e083df0f640f744c18a6a13020f0c84503c10fc61f885a2825304a45a8453589b201a603483bc8a3337fc58845119dde0e7c33244c18ffa1ae4089417982f21302285c03d1bb9141e13282670715082e450820a89f7228446544f1935e2ffa273c46317ee0bcc33d44c79152298a262c39f12e513060b18bbe894b1f84358448d9ae22d347438b53131626045ec86c515f5121e6e08d711baa121c5a68c350935116e5ac84c508b6118405d848d037911fe262847e88030bbc2af847c85eb138c024830d0559044e6e08d7105ca37245a6803f05ea044a1d5c4010fb1044e3ec83ab1b821a043ec868d0225124677b80fb13a911ee34687de8237239c483404d8f26046c02a804d047911de4e38bd109ad11b601d81be88bb0fa426b44099b8226041a980fb11721c44204445995c215ec1a980fb0e221f62223c2590a951026421829288030e7c5ab83fb8dba21fc3f543f5967e17e428743e187ea0f84408870d007d0fd66ea8ddd07c31f645848680877b104c38043558cf630c219bcb4b19fe1c0c01f41fd846a0b4a011c02316a104560ff81fb040207f408a432d82f6121423e42ff85fe0b9218ecf87091d0c265058f6680832d2c061804085ff1c5461142fd841e0b4a17dcef713122752034c24b0e2a01a2175c5bd05ba0e047b342cd9eb60b3216ec7ff0b750b363ff8f7085933bf478842ab9df616ba14fcefb1e210a2e24e859a84a712742cc423b81f2166211cc5970b3108de7d885c0846b3ec4240421f9f66170210ecfb30b21083e7d9848083e3022427341ef9722175a0f0c3e90efd076e4ac82aa834704c41fd41298ef2116207ec4c1065903463e28b56816725940f840778d8e01da028c66116a100fe248803d85ca1092011c02316b600f43c18aff041e00fc3da8bdc807f00fc0118b5b007a2d2c06182a5130627045ab83d701320fbc5e488f7168e2cac07e817d14c206845a6403f807a008c01f8b5b16061e0c32788330f8e2d6c3c187ab0f4213c44388b70807f00f4011863b16ae0f5c76d8b5b160612e46ea87831f623c5c0288b4b19fe) (q (ReplayFast.packedGroup 6 0x3b6c5ac8f57078e008c5a78d851e2e03d46ea877909722aac0288831087210b45218d7319da13a43ca82990ee612a416184c50e060fdc46c89f3056203cc5ab8b5104e20f1c0118b4f085a0a642628b53010611dc201805e85633d9c26b8a9313862714370898f02aa33fc285863f0fb23a1c158852b0f1222fc28c845a898b0f1c0118b4f15562d443bc8b5316960a5c25a445b9db62d5c2dd876b098a161c42b86a481eb2d441e38023169e2d4c22d84d501e62d5c5ac83c700462d3c29c8083018615bc07a44d596961be425ac66d08b9116e1e38023169e04ac0798b57025e263c5a5856f01862d4c4548b590a7203d65a3815d152622f416780f4885b008c3158b4e882f222411a43c781e62d5c5ac841684e32d640798b5708b610b474f80f316ae2d6429c8f571bfe2d441eb8edb00462d3c6c28f170ca6031c06480cb0186213c25a85a3169633f41e3878f1066179c13885930b922c3474384b90c6e06cc5c28c1f0586135429588c515d61b3439a858713aa17f426288570ba22a5c2fc445b82a60b2c455442d96b210b444080f316ae008c20bc6e505960ca620b8a0081e70ca45ac8b570ba60b3c043836d16a2143c14883d716a2290c079802f00fa25a2194cb5116a629dc18984c708b6229c1948b5701062d2c5a88833021228f226dc02f12d1116e5a9845a858f2d5c29f82c709b60a0c1ba86b30d7702bc1ca46b396ae136c358c3750c4a1d2a352c2ed05a50cc65ab80870a7e0f5c109403396b214ec54c8b35066200cc142466782d62b9a32fcb4f0cbd1986114872e8b3b27341c04597853230722c4c0c716d50a0e5ab83d7010e0a0a264c6510b950d8e011835194ee0d8a0dbc35106cd06d60db81b50ccd11a60118308835716240d540ff930e03fa11bc4c916a5006e11b801b0b2d0a061408b4a874f008c1d341fd8b3a07f205cc46901722d6a260c41b0cc1044e260811287670ecc428468f942a214203ec07d16b51a361318b528d13108c00d85f08d0f0cc45a9434f97260abc1a744bf897e2a6c12145e796a2205c5b941139b0a2d3c3b6811285a7240c11ac5b90bce163c11a82d28d0b361c5a7802301a91a066c38b4f00460ae66e082b8846b08d400d820e8cf32d444198b9d066518665808b5a843b006c10e46178036185a1c0c01b0701179e00d857c8b3b006c2ce45d18036167a2e2c94116b5168e00d87d08aaf006c3c045358036223a28dc01b110912de25b8b5a86b3006c1ac450f97de2d6a27dc01b162513ce00d8a4889b7006c1c144b58036266a250c01b1565126600d880888ff006c5184469927e2d6a22dc93516b50e1e00d8386886f006c119442f803624421fec74316b50f8e00d874886bf0d7c5ad43c7803614a2189c9b716b50b1e00d84ee8353006c19541a396b61e5c48e84f282c72d5c76c82ab0bae15fc25040b796b2086c5a88a43134a212c5a583f307c611fc5b24033969a02ec15e401b83da2d4c00d88a117e9006e0f68b51085e2c043c681a3169a290c163801b0a7600ca00dcb59062625045ab8baf07ae14fc043801b01a2084c12c867d02c500ce0d18b4d058e10dc5a8878d03da290c5a98a7f085e270401981a9120e22c43a18947175e2d2c1f7804b078e2e1c05b42c796a607b41fe41a396a21e341638b0116a21e340d18b5906262d5c00d853f07ae021c109825908b628f2163cb4f058e116e5a8878d1602068c5ac831316ae10bc29f83d700360a443d7851b0419096612c883316960fbc061804b1561068e5a880330f1a1d0422d81ed16a62d442e28b4f0066270421781690a760a443c68b0116960fbc061804b009a174412c868b053a11a40eb822b026a054c0d18b57021a239c1898363120d11a621781ed001a2d4c2e28b4f0cc6213c29d867b037230cc16288f70a3602da22dc1ed16a62d442e28b4f00661e34021874316960fbc0618123053a179a21bcb5314fe270426d43098cc60a44114853b1716003448d884f061110be5a981ed00460ff62e28b4e87e3008c0aa81870e310b1e06580c316960b1a1f2c08b164908365ab808704190f865a680370e150e9e00683a385e606e21b1cb4d001a14ec202870b006a213c55186a912f61fea189cad9136e2192109c21306d506ae01181ab001a0c4a1a8c08b02c50a061408116868707c425f434196962e0c3d283e3022d0ca61b18b5a844b0894374405996ae0f5c02c4309837219ec1624285920e2cd435440b98d4a02e41a1405d96ae14fc04380d106d602e402e8208842702e4068420d82c6034205ecb4b1b363664106821317b22f6c104831713320ff405e428396ae14fc1b540bd80fe2d2c4cc83a3012a0f9405e828516c90a065c3831684a7008c11dcdc119fa165432886790a0a1ae42ab40cd9b8203320b1c36b005e01743a6412799fa16543288271018a2e4c5a58b3f0a1e21fc52c8cfd07e1046e23289d2820b1b7c08d40eb82d621f2066c9d506f21872047cb0b0652226a042ccff19da126203ecb510037006c5a7878d1486225c1b9406f8532209200dc1630f1a2c04075808f1696006c5d48a1a8037023c67f827100463704062825310fe021c1eb808501962d2c1f78f1700961e345ec801f00362c045ac8f5713e6059c5a98e871752194c04189c111621a145a68d7301161d3c11e8a3f074e092c03e82830502) (ReplayFast.packedGroup 6 0x37fc3438d730ee601745a88a9316a6228459a851b1baa0a2c1bb8475169a03f40198c1113862c3c44e8f5710623c5c6c288810cbe2b143358a9d07be33fc02783cb19da172457c8189030a061c032803d0412153c30386991ece12a43378b11031e103c28a88bf0b760eec10e407d969621544c8875507c21e3c02d836280cf02fc1f580c316a22d4c4508a9308ea1a1c5a6805d01fa00cc60889c300362cd4587851b02d214ec45e889d05221b840558067169a1da40e385ff07321ad40ea81d9184d019e5628a9d07be019c1e583d7067a0edc0c48185030e107c24485e080cf030c3438b4d05222d4441886e115262b1454e83df079611b40788333030e06f4051860704d600a43d08a01080d01765ac872480232d4c02e815716a2126429d88a7108a00445a7883100cb117437084d7030e27fc3e04011882a004202ec53b16a210545a988a71152211402e8011169d017618e8b5080232d340d58b51005e2d3401186f716a6003427182f308fe198c33d83a700060044162845308960f844d7899d098e211402e81bd02f6100202ec02302d20a4400f807f00b608f4286828700fa27ea017cb59004601945a6800d05e6105429d8b5301162d640118065169a06ac29d802f16a22d4c1488169064a017400c801f004201fc3c9805b047a15143c7892f04fa015403e88a1113a02da02ec02f169a2d645a9832500ca12640d584150a762d4402e8067014e228433183a7002e2d2c55f89a48117157c5bc805d01162284053cb590356241a045c4e30cf61bfc17783e7065a19fa03ec4990cc609641d38607002e1972033c325108a22a4483406596a224e4017cb4d16b2008c148816916ae006c043854d005e085411e806306d901765ac84050d520f84213403b95220d92017c1cb16b100ae6b88b4d05ca30b426440278bfa105a00dcb5707ae0174032802b00362d3c0178b4d16ae2d440138b5916a629fc02e83d70a9a021c483807d0532205c0db401b80ca00bc5a68b5716a201741eb86530b0a16040138b5916a6021c2a6801b16ae019402e83d7005708b41158354803700ac00d8b6f1b0e01f432a401b804e2d6474380651bfe00bc6b8877300463704062823906ee2d5c2e982cf0a9a021c1eb836b00ba194c2c085850056119c1048c23172612a428a8407014e2d345a98a7f1e2e3b6c61685c1117e1e2401d81a900ce006c6e0802716b23a1c5ab854d1eae21fc0c98dd513ce15e422d84fb1ecd006e0138b5916ae0f5c02e80870a9a0dac0178b4d16a629fc32980650b02008c2c2802b014e3c5c2e98e871bfe37042038d710ee6031411c8377059e119c1048c23172612a428a8c2d0b823b6c45f8789007606a40338101037a010c00d8f6708f211c44838339061e228406d83c08037009c5ac8b570ba60b3c0998e8700ca37fc0178d710ee637040628c23172612a46768c2d0b821e2476d88bf04720ddc28a8b4d16a629fc168805d07ae3c5c7ab801b08b63a7c24d88a106ca33f446a8317177613e203ecb511152020c5a5883709c212d2033c48301b2241c595403b805e2d3453f80271eae2d645d68415086a3a7c7b38f77003500ae011802f169a2d5c0138b5916a629fc043854d07ae0dac2e9816b02ce114421d84490352083407b8299051a140c01c80ef0056037401d821116c901965a9802f169a01745ab83d7096e194a02ec02f169a2d440618b4b0196009c5ac8b570a8e0b2c312837b1071009e013805d005e2d342e2405d96ae2d4c1eb88a71152019402e8b4f010e009c189861900fa0d7c27b808306d602e45a58b5104b2290c33e84db0cf101965a98027062600bc5a684650b8a22a4453861906be13da013c02700bb00bc5a68a7909e100ae5ab853f010e0dac1098968804f2d5c0178b4d004e26bc4588372804f2d5c032839f1dde3b6c6ff8b4f00463704340802f1ae2030c67e824b055e2e4c2548d8715ca0cc429f83d7073a08242e0852b137e3c5c0158027135e10447b38b4d057e3a7c462805d0a22189442b82cb06063d5416940659bfe1a045a780231b8200bc6b880c319fa092c5ab80870a7e0f5c1b581070056009c4d784111ece2d3415f8e9f069e017431280ad06fe06a202ec681169e008c6e0802f1ae2030c67e824b172612a46c38ae516962d5c1eb8f170196075c5ab80871b8200bc5a68edb052a09fc4dd805d0fc604342e08f551d122bac462801a80572d44015402796a2009c015c78f1485009e5ab83d701960a545a7802301a22d5c043853f06d6084c271802f011608fc1f284570086009c01580ad06b100ae15982d902e605bc032802b03e5009e033802702de05c40d8401b805e2d3476d8b570d9a116c00d835301f60de420c8dd481e7054c006867680b3101453b86a680a3022c28b874f0d52241a017c05116ae020c5a58b5110662d5c5a88b5300a222a44538059108a0a4404383d7147a00ba02cc2b1169e01443318b5701e6020c5a582c7004614fc1eb808706d60cc41488b5100b20f943c7850d140220cc1fb80f305622d3c0118b570522021c29f83d7176e0daa1fbc6070142193c43c405196a6014422742c781e62d5c1588b4f0046041c29f83d7010e0dac0a982c7065202ac0568437078f0dd41ca42b180a209c65a980f594ee13c202fc0230cc62804372405181e637fc5ab8b5116a6))) (q (ReplayFast.packedGroup 6 0x3a405280d6810b269467f8ae513ce15e43b5861d0556175c2fe8857120608d45b089f2805b00cc5a788e7005a198c5a680c5114200cc5a7802d0cc635c43b98b4d0092032405c8dff140616042c28b3b151e2a2427588e71d3e3c5c52688a9061e008c6e086851b0e006c1f382f5021220145c38f671d0e3b640738377010a02e40198a03005a22845a78b3b09d601241878805004614ec2c08585115208a4059816d03c102166ea80851bfe00cc34283771db235c43b98b4d1d3e2d3c0118dc11b0e006c6ea808f108a06d433885c31dde2a2c254802b185a207455c86cd05f603341cd89bf0b39021642283bf0b862d2c67f8b61017a3d5c254870315ca279c0428ab911d622fc2bc86cd0c3a0aac2eb85fd10ae0e04481857f034a08d2016c0b91bfe2cec5478a8909d6239c0eb88a11d3e3c5c52688a9061e00cc5a780231b821a146c3801b005a023404b8429018a0346427851a818b0efc5ac40979baa023c42281e1077e06d43388eef19da290c5458b591eae034c093825302121c9c40e8cfd15a62ae47438ed91ae20e6c36682fb137e2b9442b82ed019a27340fe408d81722cec27588e703ae22841878033169e034c5a5402d969a280c05c85810b0a2cec27588e703ae228478b8a4d1152305c1878033169e0f9c04b80d31696023c21481b905ce00b423480d116b210447aa801b09660f9c6ff80330d022d3c0118dc104d22e4c254834f169a0a4435c8d7303ae3a7c6c383d5045210a44ca81b905ce0d2c44580b319fa26ec5728ed911761564462821d0c3a15e404686bd08ca33b44908196812f22841f38b4d01722cec27588e703ae3c5c52688a9182e0c3c0198b4f1dde025c77783e71bfe1a045a780231b8209a45c984a9069e2d3435c8d731d3e0c3c6c3801b002200347438f670372213c47582e708420b1428d802d11163b643888dd5169633f43288ae519da1f6422c89e70aea12442bc83810c3a15fc4c084090ada171c062409796b23d54208809701b204144228f6709ce281c2918b4b01421fe206cc3e71bfe1a045a780231b8209a45c984a9069e2d3435c8d731d3e3c5c6c388450d7a290c2578e870c2e30b42e040d3911602fc48440d180662d3c00d8f6713e22fdc5038a0b13a62d2c44d8465085214d204bcb5907ce00cc5a78023003608a42148563037221e41738097005a0d2c47f867f01a605e42518a27023503160f18760817324e400d40b7880a29fc1f040a796b226bc00d80579442015a051c6cd13aa231410e408d80461c5c419877d0dda09e40b6406f8046003433184a080af2b8c4e94041845210ba019c01b006624e45a8403380ae08ac5d8822d16a220c43c78b53008200cc3708a9300de04bc22e406f88ba04ac0e888a91402296c1738b59109e19ec1f389a7099a28f4162829700de0a1432a81551696111c22184491116079c051406796960fbc0f588f680af09c4033853b16a601043708a9309ae271c4e289c316a20ecc3478b3b158620c45868655050a101402b8b4d057a0a440b480bb00fa0fc4555407d811a2cca033cb5316b203d2032cb53003601765ac89af14ee21bc317860113a603ac28e4057952623745ac89070caa10145a683e1052205a401b80570442159a020cb5301ea2d44418878b0082061c266404196b2074c0538b59008237047ab80330dc23a7c0338eef16a220c403e8e8716a61c0c3c58dff1e2e04fc08781d30262133423b84d70eaa146c6768cff1baa1784032841300d2194458689e51ece03145c9834f07663de4254822b11d62d1c76c84590aea17f411a890300ba215a053c6890535017633283ab0921010654986e100ce2d44418807d16a6152c061878b07ce04fc098801b004619ac02e87f7099a263c0c48041075e029a02ecb511062008c335801b0c6a1b8403e8b5301fe1e2c2f087cb160e1a3432b8869016e2d4441880230cd6197c019807d021e006c187805d16a201ee3c5813f0262269202ec2b700ba182c61f827b00f619a415a40b791e62ea42668333067a06243cf841e80fb2d443c5813f026202e2033c13f02621b84549801b16162464326806716a220c43c583610f9a02e45a88c0b0036030c1f7854b11ee02dc03e829901c60f44336811680fb2d4c1f780c316a2006c114827900fa12fc1ee811681732d2c4d240b78c6a08da033c067169621045a8878b0ea1019e0338b590c9a006c48c8b0b0dc22a4c5a980c307de2d44418878b06c2152c33585670f9a065418c80a796a21e2c09f810f02620f2c2608755030a0984136893b0351019e5ac80230a76193400d89191616074c3708a9316a220c43c583610f9a08a413c82250cf6019c5a580c307de152c152808b853a01f600d88f716a6038c06f84be80cf19b42cb834280bb2d2c0618b510046197c0278a9307ce20c437085670cd6006c5a980ff0ef211dc2668333120e04a422e8189030a29c40c3833b00ba09841c38041035211942a481db075e1fda02ec77916a62e9c30389850cae1e7c4348971128500ce5a988a10d0e2d3402e81690a760a445a888310dc22a4c4838c11113a03f44e1807d16a22d4c4508a9308ea1a1c5a6805d01fa00cc60889c30a760a1444e816900ce23cc04580230e160f8407480e5014a1eec0de878f134a2d82045c0c307d6019c2578ed9003623cc19e87031d0e) (q (ReplayFast.packedGroup 6 0x17f411a80679206215c33284591d0e23aa020cb591eae14ec427891b129205846ea8175021a187c0218963117209a402086b513e62e4c3288a6b05c23a1c2758a91151e2b4474f8b0500ce27e42a181c306ba073c1a240678036261c4c288071e2e2cfc42980a2804f3a7c5a780231b821a046c3801b130a24b40134065969e008c148815b045609140cf817d169e0a8c20c82e107ce0a9c1f1805f849a160408a81f4806b006c0088325114e23741f38a2709d600cc5a78023005e056c0cf822b052200d4028cdd50ac605f439b82a302f20a9c5f481bd016a1114283825703ea101c29b813c806b006c00888a711ba27b46ff85651e2e288c5128f55151e267474f84bb082200cc5a7802f05e63d9c01181531db208ac1928eef10c637043428681006a3a7c5a780231b821a046c3801b130e26144938026806b014453b8033169e0a4401a80890046056c01e8059880e1194237818f030100d60538033169e008c00d84bf006901466f58c1b09520bdc55c80470ca21f6446285750bfa08d4026c90310ae3a1c2484027900e3c1460d82ff095219441a787d9137e2314013403d803600ee31784a4805f00cc5a780230522006c00888a71386000c00b86630372280400680790b122d6405384bf0142237425d8a8f005e27bc4f587c3006b1f743f2848b00c900be5ac8a77003600b64e9866708e5005e33182e8802300445ac820b1d3e00bc76c802d003600d46ff80330d022d3c0118dc11b0e005c5a68d71135e0bfc5c984a90262043c458803b0ca200f44628aeb069e29dc4b68f1708223d545b18b4b19fe0f9c4ca88f317ee0ec4676870300960d1c24383d91ece039c4bf861d091a058a01ecdff1b82172c5b18b1c805f005c5a6801116b226bc458802e802f00b400d801116b200d46ff820b10de29dc2088f55021e04c40198b4f00463704340804d120e011c01e8f17061e2e4c2fe84a916c63c5c3318e9f03a6008c00d8b4b01860fbc025801700a223dc7b38e871db20cf411a86cd118a240c42b85d70922275448c89890b8e10340a38af914b9005e00b83a280a3054c5a3404d807a00cc5a780231b821a046c38dff009a12a417f8b92809b3a1c0088b5904163a7c575802d003624e46ff80330d0a2b4c55c8b4f03a6008c36682ab117e3b640a9867b005d00f60198b4f005a006c0088b59006a37fc53b810f0262008c6e08d87120e0c3c01d80470ca2211428289a50079011e6c382fe807700cc5a780231baa2114114806f148626945a582a507de012c045403590b2068a017c02d021e211409889a517522d2a008c03b00662d3c008802d005e37fc08788451baa04c40118dc11b0e269467f85950ca200d4282803d99da0f3a01ac01b008e3bbc2598033169e008c6e089391bfe1a046c38cff0b2a0abc5c984a90a563a1c01a804c80770044016801b005e37fc08788451baa04c40198b4f004637043408d87169a35c401d89a51d3e33b45a58cff163a0bfc19b802b0e0600f4743834f07ea1e2424386cd0c760aaa026c8bf0881011e0198b4f0046370400d89391bfe1a046c38cff0b2a0abc5c984a90a56011c1cf8ed90aea012674388be808f26fc01aced90842017a008c02d021e2114521802d021e211409889a5005a006c49c8035169a2d2c0238033169e008c01a8b4d05222d2c025801b127214ec0b4802d07de01340e98663109e012400d89390b0a00d45a5830f0022020c7b38ed900662d3c01180351d0e006c0178939169a1ae46e08dd504d219446b98d8719fe2b942ac8dff0d022e4c25488bf16960a44025853b02d20fbc026870304363c5c676857700a218747ab85d7135e0e04269857f14aa039c2b640518bfa00cc5a780231b82006c17e861d0bae215c1c089030afe08d423d856c8093241c2028a77016e01643548aa306c602ec11581bd0cf6014407288f6808f074c0198b4f00960fbc0188556808700cc5a780b7120d01065a6840514ee1aa40238aa2806b3c5c016801b005e24e46ff810f108a37540e9813100662d3c0118d8714fe00ec48389a51d3e33b41878b4b19fe0864381804b07de23dc16681131d0e0f641eb84a915d61b3476c8647019a175c42b8303006a16146108f67070215fc02085851d0e2d2c1f78033169e012c3818d87004637041e78cff120e0c3c74f8dff135e13744b68a551116039c17385791302123475a866300620d5c50084f280833d5c48182351eee3de4241849303dd00d653f8907140500be05c8041005a02e40178033169e008c29d8193006a2d3401d8a7f120e0c3c2c2858100f600cc5a780490192008c1148b4b00860a941f7827700ce0a04268834080df211412b8251134a0e5a021c033169e0124064802304522d2c15283ef011500d601680b903a60342017c033169e008c29d81930452074c1488169043623ec47e84690cc601bc00e8043006e213c2c281a901660954127813704b613445da402d803624e4019802d120e29fc1348681169e008c6e08b9314ee2d6405b853b169a05a402c8035080a0034551884f0d5202ec148807d183e03cc76c8e8703661e24323868515a214ac50080a90156198438886b9005e3d9c6b98f571bfe37543c78033169e008c29d8dc11b0e006c78b80850f1e290c0198b4f004608ac095889d103e13ac4458b4b011e24941f383550a1a) (ReplayFast.packedGroup 6 0x75207ec1bb01fa1b0c20e41fd90ce1f6a021c6e1008507d65a8877910620f420f9cbcf09dd07ae2af856881b70f5c06d417982f22d6a0d3c1a716b5028e02780a2812f013c04b41e78de20c340f341df87d2077a0b8cee31dfa3c3c2c1817083cf0c1c06840ff8b723b044aa894b01fd076e78781da83c314ec34841d58b563bec2fe8f0f10ae3d9c5ac8f5508220752093c5b9024d077e473897d037506d657781b481ef2c3458088e2818b3ddc7bc83bb092e125406240d196b6244407b823101a1029602780a4825323342d0812880e701cc0aa40db810e036a039cb51169a0a442758b530b16280c46e8b5902d21bc41868307164201cc0ecc1d905b501ce29d87490846213c312822d00f201cc46388e3047e09240508b4b161a1de43eb88330f8d07662f889fc82e3215c78581d8819f033c0b841db90ae07520ecc3b5032905060a0804082533bbc6f0869f1c16233c42f8ddd1be616947558e071d820b044a58e910b523a9c09441798aaa14c42264041808205e20eac5b90ffe049e093895483a32d6c55241cb90de29dc0e540f581ea17a20e7c4ad0de906d60da8b5883971b244f141c990da278a0e3c86f08dd06de5798b66806b2d640e68601006a11ca0dac62f0c5106ce78183a51e0906564988194832f3b244988196829324c40a441299d9224c409441b18bea0ffa06bc5eb01ad06ae53f8a668353345468986af0d5a2d9a0d3c5630a490696245854283470f5c47441978b9e16646f1826f1bee168470585a705ae0ee442f85ab1d5617f476085b91da603fc3c341959ece0be47b781490b7e3d6c3c38f570e79059e5ac8167090a118205bc58b164214a2049c093016d03c632080f083272d3401c8291039103fe7738f7f1111022e3138b590c0210c45f58aef0a3a022c43981cd01fe0dba0c7c7850b6d06261cf8b57081e1d9c3b2839a830f162c2a08aad089905860b08d9a830b21bc53b84fc830321bc5a9417b938e270427741798086073208cc82b105e2d9205bcb4b02322df405b417586363aca0b9cb6509a2080418f41639bd2058c6f54171813614ba0b7c2ef08bd001e53b800682db2d4c4378a770a8618bc0d3414982da12f40a4416d96b212f47b885bf0e7a1962094c4bd0ce61c4c7618ed31d7a04a20b1c7f10fda07320b0cd990d721dbc5a6415f879a194c183862482af162c0aacb5b01232c845a8404380862862003cb5916a60734309886b000e150a032c4c300ca13f203ac09100e9010e0218a10829f1a8c3508b6682533b447748efb025105267b885bf0cb21b9a08bc6e30f9101065a786d7143201042b340bd8bbe02f408b4141969e088c370815e827b2d3c36a87c9032a159a09bc86f14ee00f2094c5b10b9a16cc78e85b5060204a2099c6c9144a13d203ac0750a5d04c61eb83c4825316e47a886591ebe049e7b78f7e823b0cd419f8394822f2d4c2ef8a7f0c7904562ee81ba807b107401e84fe817b00cc05e40d78bb6035a06ec0e717c60372086c0c7019210aa082c1bb01ad02ce5ad856301650406395872308e503fe0f1832281fb26cc4da81ba816702cc5ad40f796b6158c2b485f681eb2ca430640f3964e1dda078c1d30c6618c2077ca73095503ae0f4884c81d307a415d40e78d3a2d2a072c69b1695037e34a8b4a81bb1a5c5a540db86460dc206cc64f0d25035e0e885d881a70e2477740d180e202bc0dc40c583be06f205ec731169902ee45688af037502e60618b4a816f04745a540b59442287c5b340a9882a02a2059c53f070902a65ad856116b608a429d8526814f158c28f40a596921822051cb490c09025e5a48602811b2d142f1408b96b221ac51189dc810b00040dc400b87b60f22004c00b167a0022041cb2f001501f64d1800a80df268400540079132001a032c893000d010e448800680831bcc003403d8dde001a01ac6eb000d00ce3108006805f185400340278c1e001a012c40b001100060a7800080470524000401b804a0002008cb510022006c5ab401196a200441eb84cf16960c2c1b980cb0045006e00d893880470ff400dcb5103da00465a9801b127200444e1813f0282008c5a6810c8047006c00888a710c6270c09f814100662d3c0118dc10d0a1a04148802f0026003c115815305e6067c0ad8ed91ece01040198b4f005e0bcc7b3802302a63b640cf822b001e004c148801b00220c9477788a7138604fc0a08dc10d02267446e84bb1d3e2a3c013884f123623f44a481611baa05d4086804312c622e413486b51bfe2e4c328834f000a3a1c78b84a9137e23ac570866507021d5c77b89d50d9a1f646f584b10fce122c01e40278022229c46e8a8f09d612ec4ce8a77082200cc5a7802f05e63d9c01181531db2056c0cf822b0522006c1928eef10c6270c7aa803513a611cc2328ae900b601946ea8dff1e2e009c4fc806f00f70b842ea81c90e520c9a037c033169e008c01781530022270c00d803513a6119419288a711ba13ac0328dff0d0237041f38eef1db20bcc7b38411133a12ec5478f5515d2375478b8027008e2e4c254834f0ca23a7c0378011114e23745048a0510ea066c00d832500662d3c01181530522056c1158465048a04d4044805b151e12ec53b819f10c627e42a7803d00ef1f0c050818d07220ea44ba85d5179a072403b818080df15944948f05137e)))) (q (q (ReplayFast.packedGroup 6 0x1f5c296817310920182075c20b071900965908b5b0b162d2c1fc802503462d5a012cb2116b6162c58c8b1f1ae61dcc67f824b1bfe0b0c265824709522d2c1fc804b0ef22d3435c8eef16a63a1c61f851519da2c740d186f1140627a476c880b12a63a4445f85211df6045c77785af1d0e3a445ad86f1060e2d2c1fc81a31db2293c1ec80c315fa012c57c8b4d16a6280c33187031e2e33fc6ea86b91ae63ecc7c38025133a2a4408e8321065e3d5c1d88ac70bfa27cc0738f67014a049c56e87ff1622215c6c38f0f10621b844ed80a301e5009677785af16b62d2c5a98c3f1d0e3c5c0258cff1baa2d3435c8d731f663e1c74f802501a23d5c3178a5b1b0e2c443908ee30b9a3bdc42b8303032a0ed42c680eb1e15045e5ac8aef10de29dc605862f135e04cc12884eb13a602d40c689eb033103ce2f9875281cf2d2c2af841501cd03ae4c080fb13b5039e30d812d08f9028e235826f014503467b38eef1d2215ec7538efb0b5e17f40528a1d01f626240ed40cf911a2dc2052cf671dde3b8c2e68ef710ae1ffc0ca8127076a3ddc7bc8f0b1466125c3f540a38ebe062204ac849032501f65d3807d01cd02365ac853b02cd00be1ad82e4804f009c0178231045e0a6a017c02f011a2d3453c88170d9605dc41d87af16ae2d4c4d7861105e100be013808d169600bc59083ef03462d5c0618b4d0de21b04186822d109e1e02046c663004e1bc41838a0080cb3ecc5ab8095076a0be40ca83ad019d00e630081ca804f009c5a9402f969a205c3658a7902ee06dc281814d014a00e2013c6f5133a29dc0d3886f0de2280c605830d004e1d1404686f50de2302c547830d060e0f9c50181a714ee00bc032814d041a216c0c28b1916420c5447180d102be2c340cf842312921de44198263022d019637a81a7133a1bc4501802f18162a24547874514ee21bc01380a30c1609ec032809783ce0242032c9af14ee18443bc883301ee0bc453682b5047a01940ee848b102620ea046cb4b012e30fc590860b030209ec0a682b50d8202fc0e8402f933a302c5448a8f0e8a13ac53b886f004e2bbc4d786c10da6274c0a2802f169a2884046814d030a2c6459081dd0916053c05380c710261fa44168029028e03aa046ca7710de009c051860b04f603cc15a808d030a261c245814f10261fa441680ea834f069c5ab8a7707ae280c013816e834f2d5c4d78a77034e2d5c33187af018e030c5a58253164202ca0d3c7af018603240488b4b047200bc0d384650449094e4d78a77005e266c590423996ae247c29c899b087a1b42017c6110ef220cc1294027805e009a112cb5707ae2d3454386cb083a05be043823880a7053c27640259696138c11283ef082a118c2af828705de09f40b7865300a614cc23e8025025902d653380b50a8509de0c581cc84a72d643138c2504a609da07fcf670e6a1f7c07f4147809e1ce410183ec828b05140a38626836f1ce42844083810606da07ecb5910de03f2112c55b07e608920d0c17d0341077e32581de850f157c20a852883932bbc4d786cb14f21edc3e981c8850b28040e8423985a208e2140c425101509fe1ae806a83b703140ed4217842e2d9a05bcb2116b6157c05b4027804e13e213bc46515b611320e4c1cd0c0207220ffc5790412279a0fdc1ff03f6278211ac23516a5063631c8643031a09dc0a4420d969a2a1c1064217842e25ac4b381cc841b1774106424f9152093a003c00716a509f65d182ad02fe19ea082c88d020905260a48b56849b205c55b40f1923203c20fec91503f908365a688170499027e04f820c84f32d2c67f870305a907de0cf817d03ed09de61f8b4a838f34543578d12816b2a3c1314009801202d20a4caef038d0256777874680a72d2c04a80531095033e7aa8f5b03d2052200ac0150026033a138c5ef0ea509be78189751e0906160c28b5283bb0f6c32941d59db63a7c43081dd1d56254c3998f5516ae3b6c1cf81d484d72d64480886b16a503a6116822b0536162a04fc3f9013e0b9c0744261888611240e241218242309a12dc2030ea50966187865a84af3ddc208843516b109560f4800a80c728dc51d8b6680ab0154031838e84a72c34536400980121a84150425196b226bc30081cd10d62392053c0a716b5093e06b862881bb03745a54007800e2d62126c6cb0a0508d62ee8234847f18e42a940bb952202ec533423d95de1f544bb8a39042d084e056836683e72d6c0f9844c841715541094105837617d4082408d969e2d341018774807300e404641d983b22d6a0e5caef039507ae20d89c7152606aa06cc0d9169504ce0998b5881bf07ac5ad40af84161f22042c0df169500a60578029010908e65ab879081d3158c1c54061851e03a2029c06100a60e3a11bc48f046d076e4ed81da846f164424081e905c508d65a98a870301077e18881de84472d6453c89af0445089615482de84472d643638a2508e507f64d981fc843b34543568d12840f18b45a940e5932602d206fc0e517ce037a102c501040e08145b24215877e06ea109c55d16c903b614c80ec81fb2bbc07e40d990660362049cb4b0242024a108c5df121623420f4c58b01eb2c845ad40a581ea029206dc54d01b5046648681e9023106060c084fc839f01141c5407380e6073a03ec07d09c9083605f81b884172f943e541d5929e) (q (ReplayFast.packedGroup 6 0x91c2548b190b1609541ca8a030ca60c1c1e98ced003e20cc06789c310c602d430380a114022dac0e8401f9b0e03e46ea84b90b363a1c1bb851512a62d6c10d86630d720f9c5a58999043227a44058e910a42007c01140259ae22c642c58255140633b401784cb048e12a428a8953004a20cc0678b71027e270c4318a67017602d409d8e9f0c0e23ac341867501a233f468a8280804b001c40b883b16422d6c32983d307b20f9c1ca830d060e2d4c53f800b16ae1b0476c8e871e2e3e1c5a58cff13321c0c212880b1d22148401880238552009401140319696012c003881710760f9c5908b5b072a0c345a9800b16ae1b04491829b109e17c2012c4e305de039a011ce8716a63ecc5ad80d11d3e2eb40ec401f9696012c5ad821b07ce054449188c100621da4092852d02e5002e3a5858a800f001c5ab801f169a2c845ad800b07ce02745ac8023061e296c5a9402387ae0f342c5400b96a62c845ad800716ae2d34005819f07ce0f5c0af858a8017002c5ac899d1d3e29dc20889af1eaa35cc3b9849d04d2132c2cc8d87003e26546ff8b2116b6001c5ab839f1db6158c5a686b91f663e1c7778ced185a27a425384a905ee2ae44a985ab1e2e07ec33183d70bfa008c0128f670b7208dc7bf8f6f0ffe215c7878efb118a2dd467e804b054a07dc04f402585de060c43b826516fd008e68a8d1315521aac09c808a8017007c5908b5b04be001e5a98b2116b6162c6ff83e71e2e007c6b98773093a2d3435c8fb31f0e3bbc0f386f114062d647aa8c0b1d0e296c4d7841115de29dc4ce886f1b0e09a44e9803d04d63a7c26589f10046032c00587af040e001c6168ed90e12103c0b189e9032e05d447f402396422d6c2c5801f03ce2d64501886f14ee2bbc4d7803d00461bc460589d313de27ac510898d15122c7c3bc883316e2204c3cd848b0f9a081c32180068047265400fc0250c2235cc3b9849d097237542cd8b4d0d722c847d98b5b1f0e3bbc6ff82e509960b0c12384a90b163c5c378830f16a63a1c06d8d730ee637fc0128ced05ca0b0c265824709522c845ad858b0de23a1c28a830f1e2e008c67e861110661de45a686b91dde010c74885210e3e007c06085fd031e3d5c42b80a500c1007e0128b2116b6162c3788e87169a1ae43bc88331bfe33b40118cfd00863a446b9877305ca132c12384a90a420c1c1878f170c223ecc7c38eef003e02040528f5701620094676802319fa2c845ad858b1bfe3a1c5a686b90ef220cc0218e91003e2b740408d730ee60b9416184cb048e12a428a85210e3e198c58c8b1f0c223e1c77780e11b0e2a4c370804516b6162c378830714022512022ced9114a3bec0228b5b0de23a1c5a98307061e2d3433183e71e2e3ecc0cf87690c4a22ac76c8065140201d2032c7df013601ca022cb5b07ce3c5c58b8045014609c44ed40459e1e215c3ff804500ca1bc41838b4d0cc63ecc0938f77077617bc3a9816903b2080c21981c481c32d6c37883071e2e37547d98eef1622345468988430d5604e45008b1313b6251407b8ed90c4603fa058cb571db60e7c29c83d711560eb41b4839d033e02c435a40db96b23d542088c0b14b6267409d8d871d3e3d9c61689e9101604a401c81d480c317340308efa8163078c07f40a596a6296c6c380b081030a445a640658e763d9a00fc02516422d6c2c586f11d0e2d3435c8779106637fc676802319fa010c7488d730ee60b942658247095214845a98307061e198c78b86111f663e1c77780611df6173442b8065003e3d5c6058a5b133a29dc437813b1b0e3a7c0ca83b500720a44777858d15de37fc6ea89810d9e3b647718ef70215007e5908b5b0b161bc4743830707ce3c5c6ff8d730ee60b94265824709522d347d98f871dde144c0308efb003e067c3b488ab1db2026c052401f9dde3c5c7c38b2116b637fc6b98773004a33b417284cb048e12a42c58e870a26018477d85cd10ae1ffc0118cfd0c2220cc6ea8b4d01b6361c54986e101c23c5c77785cd10ae1ffc5ad83e7169a3ecc022801f0e763d9c05281271db23ddc1dd853907ae0c8c04085ef06e21d4c101826081b72d3435c8d731dde036c5a680e185222c5a06dc04501b6210c77d8b11093d036e78b8b5b1f661bc41838b4d0cc60f9c022801f0e763d9c05281271db2076412b80da807326bc4c480390e69010e5ad8d7305ca202c07489e9084a238c07b8ae51a2a344c2af86230a76361c120817b1526010a04dc2ef0abe10540e780de80c315ac1a48572808b2d6c1f38fb30fbe049c7b384e305de157c20a80df084e0e2c23e804502fe0a6a011c0250c222c845ad83f900462d642c581a30de2030c12a8b5316ae0c3c0da402396422d6c06183f9169a008c0cf858b017e30aa011c02516422d6c01182a90222162c05f8b5b01862bf45a6821b07f2012c018806080e73bbc2d78f671f0e2a4c3708a5b1eae03442fe8e9f024e17ec3ff875310ae028c7874061985614b40ae8b3110921792011cb4d004a2c845ad821b01860fe402588330ef204840a8858b0ca62bf40308023169a040c09280e101c6070c10083a101d5008e08f80a101360cec0188c2b11c614b4011884900e607e2030cb5b02a20fe4061804b02422d3410d806100962d34081812501c2038c0b981c30aaa0e841c64061823e028404d86070062) (ReplayFast.packedGroup 6 0xb2c072401b82aa2d445ab83d702ae012441880ad0f1e02dc1e880870a7e041c115836b0036189403880ab019e0dd41e6401b810e0f5c09880ed0156006c50040ad809202b45a68a7911be2d5c1eb8157061e0f34043853f01c60dd41b540b796ae055c06587ae80932d5c02481570f5d012607480b71ece37fc5ab8b4f000e14fc6e080f91b0e02b46b88edb1e2e0f5c19880c70192030c67e824b15ca2e4c15784a901823bbc1cf839d04121704295815701c20122060cb57010e14fc1eb836b01d2055c1bf80c081d308ac3128307001502de5a88b570a7e043405b404980920262013c757004d02b60ab815516ae03a45a78007020e14fc1eb808706d6054c07f8329015602b406783c681d3055c5a980e914b6280a074c0e902ad040e44480a281d305545ab8b5907ae194c06380c901c203a207fcb570a7e02f4071828306ea1aec5ab80e30d6103f65a786e1028103ee003835081e7001c18440b3826e2d62048c091016503ae21180910be1028e2dc80eb0b1e03cc05140d59b0e2d3c00380d481f3361c5a78007057103ce048820e814b0244052409d81220272040c0910101022e048808a8107024404140278122009a04dc091013503ae048857c80630244018409981220262039c09100e50116048804480470244011402581220092053c091014d039e04881f281cb02440ec40e381220e0a070c0911335037e04881d081bb02440bc40db8122238a06cc091122103460488748819f024411940c581220caa060c091089902f62778090802b01e400a40bb8a220a7a05ac007047502c608a810481530774317407187ae01c4109862480c708740e381a900c628d43b04007800e2d42052c44112e617f442b85b9120615f42c7820f01470b8c0ab409f969e06c2035c22100d5022e7ab852b137e022a040c5fd1db223144bf89d50101022e2fe8f5716b22314045402790ae292c01340999eaa110404c409d9ece00c204cc5fd0131026e21f845509dd026633288570061022e366866510ae167c481875705d63bdc2be89d505c603ec10780c50b1d021612d83fe810710ac06f403196b23d540184027860616f401340819dee0b2442b8031920600c42be82e3077901f62b885aa80d3137c772402f805e2d2a00fc01f169900fe0348d870eda13645a78aa10e2a00fa039cb5b14620bd4215406590062414403406194fe1c3a029c9ef031501160548b5a8087370435b896103fe0fea01ec13d04ed00e64c4840e8063104416e40279f0e009a017c64300a5009e10f8f7f05c6123c107401f803e2d4a004c227001100961438b5a800f03d4003858a8013059429d829100f209cc12440079642001c004819c803f29fc05e4007804a001c3bc88330c9e0564003801f004a1de432788330c0e23bc5858abf0c962d4c19281df11ce223406b858b14da0c643d781dd10d20f443ce879f08dd00960ab8b4b07de2c840048b59072a0c1c18680bf0509008e133825d0655007e0118b2102ae2d5c0048b59000e198c01287af0f1e030c06380cb10762d2c3e887f50c9e2ce2004c009061e002e0ab86f080132d4c01e8007003e03d40ab8027163e2c640048b21097600c400580c30196079c01c400b803e237458f8b1902ae001c25d802f0016010c0ee886f14ee07f457789af0c5e150c30081cb13c607340b686c3120a11bc44687990f5a1e8c1e8882d0106085a021cb4b01320a940d08c32807b001c00f80f502ae009c58f8b19005e198c0048b21097600c40d787af018e032c3e88b5300732d2c32581fd15de26bc53b886f11ca051407e8a2101ae093c18c8645029e08fc04287e901c9002601c800701ea00bc0188b57035e198c0ab8b191642009c3d780c70fa22c7c5a98a77135e032c07a8b5707ae20cc06c80dd1326002441e816e80732654018c0070ef600f4018864b18921de4003864f1066181c00f8b1f097626bc5a98a7710de2c640214031807a1dec0038b4b035a00f46768b4b00960fbc00f84bb082600bc35c82791456132c12380c30e0633fc0038b211f6612cc577849d1baa12e42cd8b0b0ef226bc7c38f1716a63a1c53b899d10de23745688e9f09d62a4c5478d87043227a40e08ab902ae2c643d780311db2002c7488953117e00e475385ad143a3b8c77e8f0f10ae0c0c02181990d1602bc6ff8a0b13de05c44f189810d9635cc588404396a61f543e7848b016900f6003803d0ef2193c419815916ae042401e80f516ae162c00f84bb000e193c4198b1f01ea009c3d780c3019620ec40c807c807b2d2c07a8b570b16030c3d740318d7227a46ff880a805f052c01140258f5e03244a2402381ea162c5ab83d70ca62d3440b883a803f07b407a400b92be18e40ee8148800f024400386f5060a001e590800700162a4c5ad83e7102e07d441d858b078624ac5a98307061a302c0d58b59138e0762005c00b16a62c845ad80070b16079c36080b316ad002e003881716422d6c3bc83e710762d4c53f800b16ae007c7ab86cb135e2bbc43789e3144a162c12a8a030c5e072431c82f0803f001c5908b5b102e20ec5a983e714fe002c5ab86c11db237fc6c380f91baa12e42cd8e8706ee3c5c2098d8f0dfa1de47d98f87004a001c5908b5b102e20ec5a983e714fe002c5ab86c11db237fc6c38f170826363c37e87791f0e1ae43318a2b0996))) (q (ReplayFast.packedGroup 6 0x37417f834f003a19b44198b71102a261410886690302241408081cd13d6014a00ecdff01f22d3c0038dc11b0e0bfc5c984a91d0e0f9c78b801b169633fc10c87030186012c0d183b1149e02a408981ef1db2103c41780328013055c5018a7f1bfe3c5c0028b4f000e370406a80f91b0e006c11480a70d1e00242b180d1012203740308a6716b23d540188223002a061c29b8ed91d3e10444e9853d0de20a6c4ca82a7144e018c0b580291d0e05f408c8ced06ee008c17f85a719fa2e4c3b684a9022600cc0d987eb04e6081200cc8c50d9a19243368005169e001c148801b04560bcc7b380a31206215c24885d712322c2c07889d503e21cd452e824304ea0642000c1570001005600e801a800303d46ff800501f22d3c0038dc11b0e000467f8595172612a45a58e8700322d644ce8e9f11d63d54157851501861ebc76c83ef1e2e006c12c81dd072a005411a8214802b2d346b986b915ca170432386cd055617f400a82f3013a215c2bb861d0bad00565a58014803303d40008b4b07de03ac1ca8015817e19ea000c01501ea00040028b4f000e03ac501801b14ee0f9c14d815f001a0cf45a681810bba085200ac00101ea3a1c005cdff000a03541bb8f57169e001c29d80251ece00246ea80eb1e2e370407c8d8707ce0a6c0af800d018e02fc11680750b120f5c5a68d7119fa036c0bd80d31db201842ca8ae506fa3a7c5c9834f0ca2172c78184a901161b3447581430fbe021a000c0f5140600145a7801b16b229dc46e84eb0de20c341838a0101ba00c40008a4f187e030c00a8afd07620f640c0829b03ae06ec2ee8b4d033e056c04a4001800a2c7c58c80f51bfe280c5ac801b097626740008dd5006e2d3c0038dc101f2361c67e8595069e3a7c0d4800b0c5e2614403803e80172c6458f80f514062d6425d81a9133a3a1c74f80051bfe29dc00d886f0002375401b86cd169e001c6e080f91b0e33f42ca834f10661bc41868307140226bc78b803d001600fc0c0802f000a2d3c0b08ced003100be5b3806f120a33b400c8d9b0d7200d45a6802f077e2232005ce871bfe03e45a780071b82361c2ca8b93095223ac00d8b5910de29dc7aa8a031d6a150c46d81dd091633b415580c702c21db42fe808313ce02742bc800a80632d644d7801b00ad006607a8b59133a3a1c74f80051bfe280c00d80011baa00dc36680f9169e001c6e08d8719fa16545c984a911d60d3c378830d060e280446e89af1eaa3c5c3b689e70af218ec15585fd003223ac6ea876d13ce15e431d86cd0bae1244034808f052617746b9401990ae00c400c809c807f3a1c3668dff01f22d3c0038dc11b0e16545c984a911d61bc4186830714020f9c7aa8f1700360f6c0ee848b02be33b406381610eda020c4f385790c760aac2fe809d10ae175c034861d091a054c76c403d896201940d24037969e361c67680b4800303d40028b4f000e2d644ce86f1061a0c1c50080dd1bfe035474383771d3e280c46e801b14ee10444d78f551e2e2c6458f8dc101f2361c1ea8563054e10a40688091014e061c14d80830a6e3b64000806d0166274c49081d71ece28843b0888d0376046406b85a7081e008c67e8595172612a40198cfd169e001c6e087d919da00fa019c6cd13aa23140524023854a0e4a00ecf67003327c408d80e68017260442b80690bad002611480d8800b0554002822b045a055c14d400580162d4c549830f003a02045a68019000a0c3c5a986e115260c345a8883111ba008c01989c7082a213c0f4800d001203dc3bc818b00e100ce202853b0dc22a4c35480c5011a125c5868a191481008e1878a930a76299c4e3806a803b2d6446e401996a201fc1878b530dc22a4c41888dd16b214ec00c80230522078400e87790fae02bc1448bc1161a0152011c081169900865a9801b00b900665a98a9311ba2d6429d807f004200640558419003a2d340d581eb138a270c01180b10172024a00ec29102d20922002c30f16a602ac3708a93006e00740028b51106223745ac8081169a055c5e0830d01ee00f45a98a9311ba2d6407b8b4d10621b84019804f0082025c0c58779015901065ac80f70a7620c43708a93010a03cc022809f00822d2c4e380c304da0312042cb5901ee20c40e680ad0ef218da01ec3e914ce03ec335803d0ef2026201ec0970079013e097812b16a62a4c46e8b59169a05a441880ab0dc2013c2a5865f010a2d2c0f28193020900ce5a986e11526006c2f6866b0bb61d4c07d803310b502b65ac8099801a037a040c30f16a62a4c46e8b590a7607ac035c157017900de5a8830f16a62a4c46e8b590a76055c01b8291013100de5a9830f152623745ac830d02ae020429d8037000e2aec06f403795261b84418865f16a623745ac81bd015601ac01b8099969a07ac05e406b809e2a4c2b381bd16a6006c035875d035629fc4e289c307d202c40a68b4b10b60c5c13f40818a762a4c0b48b4d02f606aa035c04f0ace006c5a68221037e101453383e9013e05345a5885b06ba01aa021caeb1eaa006c57080990aea0e7c021808081572a4c0e981570de20a6c60580eb16b101ae01b812300d5021e22c89bf0cca0bb4051890315da033477b407d8a2a1e24366855100fa0122038cb51000e2d3c41880fc809317f4081401b80362d645ab815702aa1ebc06380c9109e) (q (ReplayFast.packedGroup 5 0x3a7c58f8f1701de2c647778dd5005619441fa86cd001e3a1c36686f1061a37fc1f38f17169a3bbc00d853b01be026c014802501b609342c48ed91ece007c1be80cd118a02ec7818ef70aea009a007cf550062088c00a801d0352003c76c834d073e33f4243807c801f006c1118f5515d610447778005169e001c0218039010d002e743800b16b100360068013001e08ac017800d0456003c009802d0002229c46e8a8f09d612ec4ce8a77082200145a7800d05e63d9c00381531db2056c0cf822b0522006c1928eef10c6270c7aa802113a611cc2328ae900b6008c6ea8dff1e2e00644fc807b000a2d3c003800d02a600044e1801b0042274c2328325114e237427580231bfe03e46e083e71dde3b641798f670822267425d8a8f1eaa2ba46ea8f170032011c5c984a9069e194474f80330002229c46e8a09140a21d40cd801b064a00145a7800702a60a440ad822b08ca091409a808900b62a3c25d8a77033e218c4fc854f002e01da019c56512523c144df85fd0146019a017cb59005b037c0ab40199d3e2d3c0038dc101f2361c00d8985125a0062011cb4f000e0a440ad822b048a067c0be8b4f0546106417083e7054e034402f40218036000419288a711ba0f9c51384eb000a2d3c003800d02b6067c115829100a2006c00088a711ba27b46ff85651e2e288c5128f55151e267474f84bb082200145a7800d05e63d9c00381531db208ac1928eef10c6370406a80f900423a7c5a780071b8203e46c3801b130e261449380188043008c53b8005169e0a440108089000e056c00b8058804300c40028b4f000e006c25f8020804737ac60d84a905ee2ae402386510fb223142ba85fd0146013200cc8071e0a306c17f84a90ca20d3c3ec89bf118a012200bc01b007500360028b4f000e0a4400d8001114e270c00180170cc606e4500800d00f216245ac8031097e028446e84bb151e00644f789eb0f8600863ee87e50916008200ccb5914ee006c0164001805e29dc0118b4d01ea055c00081d3000a2d3c00d8a0305362374115819f02b613ac06e801901860ec45278c3f15fa0f6404a81808033000407a8dff000a03e45a780071b82008c1348b93095200bc4ce8e9f02ae3a1c47581d3053603ac7aa8b4d02a63b640878845055e2ae420889af0d7235cc78b8d8700362d2c67e8ae50b821b3445f8019055617f2017c0f516b23a1c0ab800a80530f5c075815e8047000407a815703a6008c075829a8047000408781d301ea2c7c58c8009108a055c5018a7f1bfe00145a780071b8203e46c3801b16b23d540188223135e1044437899d11ba12ec74f807309d60a6c7b3822b19da) (ReplayFast.packedGroup 2 0x196a203d45a881ed16a603d40068b4d16322c7c0008429001100060028b4f000e37040068b4d0002270c03080f91bfe361c00d832502ae1bc40058ced05fe0d3c5c98d71185a1044001830d1402037474380d506ee229c53f8a6709d6))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 8, ReplayFast.get4 done.1 0] = [0x400088004000000008004001000000000000000088490000420000020000000, 0x800088004000000008004001000000000000000088490000420000020000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x400088004000000008004001000000000000000088490000420000020000000, 0x800088004000000008004001000000000000000088490000420000020000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 8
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088004000000008004001000000000000000088490000420000020000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400088004000000008004001000000000000000088490000420000020000000 (by simp)
  refine peel_all [29, 53, 58, 76, 79, 82, 87, 91, 156, 170, 183, 218, 231, 235, 250] 0x400088004000000008004001000000000000000088490000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088004000000008004001000000000000000088490000420000020000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x800088004000000008004001000000000000000088490000420000020000000 (by simp)
  refine peel_all [29, 53, 58, 76, 79, 82, 87, 91, 156, 170, 183, 218, 231, 235, 251] 0x800088004000000008004001000000000000000088490000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
