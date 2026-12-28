import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0x121812))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac658ab)) (.fork (leaf 0x11218d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x6704e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x108133) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19623c45883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844e899) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21dc39867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16224447889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc31833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61b435863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10317b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122894))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2644b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10b13d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c436851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d4598a5) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xb8569236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239454869)) (.fork (leaf 0x15a2744680d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7)) (.fork (leaf 0x10e1a1) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433865) (leaf 0x124898))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x1a625c49883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1722c454889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c53867)) (.fork (leaf 0x18628c41803) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba35462895)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4781f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1121ef)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec5582b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1d632c5586b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021c43786d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e434859) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e470881)) (.fork (leaf 0x14227448821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b448831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224446889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b43584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d85d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43282d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1181df)) (.fork (leaf 0x1ea1d439855) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x11518f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1d439863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234466891)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10e1f5)) (.fork (leaf 0x1422744d895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722d452895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xde19c2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x5702e)) (.fork (leaf 0x1c629451883) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x20238440861)) (.fork (leaf 0x1762d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2022043c871) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2dc53837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742681d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c638a7)) (.fork (leaf 0x14624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21b43582d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3746d8d3)) (.fork (leaf 0x108a0f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21e434867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a473869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x111197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a631461883)) (.fork (leaf 0xea1b432863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10817b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1922a444809) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe21b43282d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1141df)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11218f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c434831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11620c05803)) (.fork (leaf 0x10f1a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2d459833) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219422825) (leaf 0x120890))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3945686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15224444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43584d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1161ef)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10613d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021c437831) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21c434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e42c839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1be17c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2b44888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x107147) (leaf 0x1e638c59873)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xca18c22825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61dc39853) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469853)) (.fork (leaf 0x1d61bc35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021f43a86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xbe16c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x13623c45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1da1b43284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xee19c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045f8b9)) (.fork (leaf 0x1c61cc33863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233448851)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744a88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39462865)) (.fork (leaf 0x10117b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x10e18d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x5d03a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea1cc32863)) (.fork (leaf 0x1762d459833) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x20220438841) (leaf 0x115623444))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x18622c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1111d3)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1d432825) (leaf 0x121892))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11518d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43b869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec598ab)) (.fork (leaf 0xbe15c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a473869)) (.fork (leaf 0x1962ac45883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744c821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10d197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39857) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbe15c27847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x18e31461883)) (.fork (leaf 0xd219431845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744681d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19226444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be3646b857)) (.fork (leaf 0x1da1b43584d) (leaf 0x129822))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae31c61847)) (.fork (leaf 0xee1a433827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2644b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619c31843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11018f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021c436831) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233464851)) (.fork (leaf 0x1d21e434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021842c851) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x87)) (.fork (leaf 0x1141a1) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0x120810))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3946686d)) (.fork (leaf 0x1a626c49883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac3282d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x114a27)) (.fork (leaf 0x16a2744a815) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a432829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434839) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2781f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238460881)) (.fork (leaf 0x1822844e821) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x104147) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c456831) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c634c61883)) (.fork (leaf 0xea19431825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a228448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1622a452889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635469893)) (.fork (leaf 0x1d61b43582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43d83d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x15623445883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1942682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844f899) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11718f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e234466851)) (.fork (leaf 0x107169) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1111f5)) (.fork (leaf 0x13a26c4681d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da394628a5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x5a034)) (.fork (leaf 0x15629c51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd219c32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda19422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1161ed)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a473867)) (.fork (leaf 0x2022043c841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x18624c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1101ef)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d638c5586b)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3746d89b)) (.fork (leaf 0x10c16f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f470881)) (.fork (leaf 0x1c22844e891) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x107607262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b454831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c631461883)) (.fork (leaf 0xda19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16224446889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba15429845) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021f43d875) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11e23445883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c63897)) (.fork (leaf 0xe21b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1111c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d439865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11318f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10218428821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x5602c)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1b23542c855)) (.fork (leaf 0x1762d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe618c29833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122814))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c4778ed)) (.fork (leaf 0x10e195) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac5282d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10813d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c436869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239471865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842f859) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x85)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca19431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x12e25449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22a452889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021f43a85d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2f45d89b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c72869)) (.fork (leaf 0x15623c45883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844e899) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1322240c809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x102a03) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10f18d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xc214426849) (leaf 0x6604c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d21c434867) (leaf 0x12589a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32462845)) (.fork (leaf 0xea19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1be27c4b88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x12622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8e16c82df01150e8606980d101150e7e59c8185040207f21cecb41062e0c6c14c802701350dae1b58c66856b0ad47e8439b856a3f3a1b6c36d19e5064e0c98c92862b0c546514393967e010c01482f687233eac5408fac871f3a7c1968ea08713374c40a8dd4870f0854214870d025d0de659f82f500ae0bda1bbce11042a383a1bacde11ba62e646ea42f985f22cfa1b9c975167e0b2417a4371850e0df21b7c34307ea0e1218ec1fb1671097629881b109fd085612e8b3883070c745a041738f0a1e1c04a41698a720c3a0b3c8eb11ce02520a9c3b707662d42093c96118022572090c15306de049c0b4817b1a5e05cc0908cbf02ce331c10a812519b9048610a81250306338467b81211a210dbe1a98d5882a735b46b5836f1ab6054c6ae436f82f634ac11d824b044f0d4c6ab417b844e0dbc1b68cf702f6060c671436f9a1a0db46788ce91a1633fc5c38cfc86db05ec66f81e5997e05f60a28cc282f705140b38cc8828b07941b6836f02f605f41b5814486df064c64a436d862a32921b5cb41167231940318c6281ab387406a8e1e86d3395c0658e5886cf399445a8e6686bb3c9c1618f2886b73e841848fa2841f3fb407c8fee831f3fd40888ff68307059c666818f062a060c6544167841e0d6c0c9816686b70c546534193991e32440c9809116690d4e6a68b3d0f12353a19fcb39040a0c7e02a828a862b327c0568ca083ef2ce40f9804f03ed0c4e051809a838f0d5c0e34311874a014c1d5430f854a128a17ec7811679065e59f82fd032e1244244807500a2026a185cf7f143e3e02184c51d167d0c165a2829d096a0bee2568b8f094d0aae47f82aa85e32e340fc42ed86362d02175cd891b3d0ba67da80ed1f6d0b9e77683bb1ddd0b967bf8f81144e28a405742d59d863b52168cf3501ce3cda165cfd705950b3e59e882c85670acc7f042cb85663f7a162ca19142e2d4a161c42516810afe1c08ba107050ae659c853105150ade7bf84b91f010ad67e5859f1f990ace7ed80f71fb907f60fe8b38855723f404a42a7863e2d0214bc0f70b9d0a4616582c501150a3e1dc83b501350a2e0fb8b3885131bac59a4283930e262c5a9427786c20d7c045427386a20d34045426b86aa0d4c0454269864a0cac04d42679ffa4032132c1bb1c6d098e0dd8e3484c306ec719424f837638c2093c1271a95092e0938d488483049c6a3423f824e351211ec1271a8505a60b48d3c847705a469d423582d234e2115c1691a6d08a60b48d3482e705cc68f422782e63472111c1731a3508860b98d18843f05cc68b42158242343a0c7c18f1971083e0c78cb683cb063c65a41e3831e32ca0b3c167192d05ee0bd8c8683c305ec642417d82fa31e20afc17d18ed0516634814502be316a0e8c14518ad073605581c9884604b20e3c35b011507067248e4b037f0a9c5a041bb9c5602ec71641a99a421d3c69141a583e62ce20d1cb39033b01845a04197967e0bd401282fc8327323c648817f8d162cea0b9cd13017234520b4cd311a66059659c81930eba2d120a9cd211716348a093cd3f01823502092ccff19fa334c5c28cd4824332fc0908183031e33e40928ca91972332c090818f02ce33e40928cfb19c2338c6698cd5198e32dc0cb8ca6824b33a464f8b7b194104860ce81a3031e32ec0c18cad02fe32740bd8c8d02e6049c0a9816502d20494090900b20123072090c121185504960928c3882d305a4621416582ca31420a9c15318c1049e0938c7082e705cc63f41a3999e32fa0cec18f0306059c6728ce719a6335465f8ccb197232ac0cbcc97191e2dd46484145828a31140588c46828b0514624418f995e02fc658418382ce05fc64d41678306063c0b3815f028a31ac6368c6518b2316c62a8c4900ee311a0c7c17d18f5060e0bd8c8882ff05fc0be817318f905fe0bd8c8a82fb31cc05e8c7482f732040598c8282e7049c0b38c6e824f054c0938c5e82a705940a98c4e82cb05a40b28c4082d305a40b99009200e306a0b9c121185105a60928c3682cf049c0af8c5c824f054c0938c4c82a705940a98c3e82cb05940b39007200a30620b3c121184d05960928c3482bf049c0a28c4a824f054c0938c3c82a7054c0af90052006305a0afc1211849054e0928c32828b049c61d814502a640047ff8c1282a704846104145824a30ba093c127028a400c8008c14828b04846114127986204965988c2c82432cb460f411180122f2400540f980122f1c00540f780122f1400540ed80122f0c00540e780122ee400540d580122e6c00540cb800a2d8c00340c1800a2d8400340bf800a2d7c00340bd800a2d7400340bb80022d6c00140b980022d6400140b380022d5c00140b180022d5400140af96662cbc5a7409b96622cb45a64095965e2ccc5a5408b965a2cc45a4407d80162cac004407b80162c9c00440778c2e000a03ac2bf000901c615c800480af0adc002405385660012028c1a30009013e0ce8004808b03040024041817e001201bc0bb000900d60598004806702c40024031815e0012016c07d000100ae03d8000805301dc002402780ea0012012c0710009008e0028023000d00860028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ade14286ae8d6b04b45bf812e87530eac5d183a88d5f0e145b9837e8d5702ac1d546a78f8e2bc455d42f588120bd22aac18d0aa91a8e59b817903b51a4e41b883d03b11a46167821505151a3e098803302591a3657883e08d17108c05583a485eb2cfc143850905e919e62f086668cef0dec5d7837c82fb06a46b88b39166e35742d4817d1af2363230ec61d09dd19ce29e861d04c10d761c8835c8ce3187416844af835212ba24bc597092d08fe2cb823e8483165c12044e38b2e138a0e8c1a903a119be0d4817c82f706a40bd462183521884286466783521884114465b83521884092435b87220d6a282c3910a090dae1c8836a89fb14f427e46598a7a13e2326c61d04c5191e30e82659e2a0992322c53d1e990f1e29e8f4e877f0efc038809a877f0efc1e38b50859b0b34169808a8c8733fc38c8cfc828b3b1417381448c830c9c1948b508c730e3c7498e731cf918de7548eab071e39cc24e463187223de40c985030a0a0dac30cc2b30c2f12041658618897f1ed459d4121835212fc3188d6f0c46185c090463183a20482311c5a91ab514f67a1845d1e8906a66908d230a7a06a459d453d82f22cda1c8c391168a14f459c46218c42057c025820e8c432cdc59f820f009a057a30ecf191e2e102a30ccfeb0475185e0be817a8c2b1a641b6460f82d22d12300c40b0bfb0fe44af45ed8b72159404d45e795e226f455d45e3853a0ed423245e199fe050c67e45df80ba173a2eec9b11575173e01c84128b97291c1f041939f163e3415b8f691ee505167668ee11ded04960a281250325171e75485bf9cfa3a4a2dcc08f07720afa2d4cd83041236122cccb37013614ec01f856c8b2f38e41468e3a8a7b3eac29e8fac8af719ec1b645798a1609722bbc5b10b7a0f822acc5950ab115b659b81d91712077a2b2c285076a0e1222ec9cd168e11744e18b448ac720dc2aec77f1061156e2da85bf07c10bc659c82f1051515662cf83ba8aab2bc45a24553967e00f429b455184020814147454f836607922a6c247059d07560ea8b9103ad14ee1008205013514de59f82870a360bd2297cb37008608140ed440b88162cfa293c97512e62cfc59a8511008e0bda291cf591ee914867ac8f6e84c33d2478e82608a3f3bcc783451d9d923b7228bcea51d75127673c8e8e892f125c24e45139bb237ba286c2671b85141e6d88dc2892736c46e444839ac235ea1a9cd611ae9099e13384951b65099e12584931b41092e11e83531b1508f610f823d1aed087e114821f1ac500be007800d01620174148802e828b05141254193828a33b40c984831a0908a60a2822904ce33ba1adc35b056914161ad84a48a073df47c844fd9ea23d9a27ccf511ec913be789826489d73ba477f44e99d363ac2273ce9d1d65138e1278e84899337ec11544c79ba23792262cdd11bcd04860908d96897f04846ca424b99da08a20a2c24b028a3312125ccc119b508ee7f2818e844f3f947f4417b82f635fa0e8c17b1af904860bd81211b0105f60e88d6482f712fc113824b047605f40bd8d2c897f07446b444af83a2359a0c7cfe7031d0ace7ec82b2856b3f2415a44a59f8e0ad21cdcfc5073512067e1839a86b73e7c1ad436b9f3212021aecf9506d50996792826484c73c8c13142d19e420b441ae8f2e85a30b4479e424f9c8e093a120ce45048108fe721823e893b38fc11a422b9c1a08aa110ce0b0441078e70481e2892f38140f044959b3a124e6c383539ae608f610f8d5e8453340c0c9421f89060d4c11e82291a4a340410f435386a63542241cceb04cf330466b415f98aa057a107cc5302bd063e133818f041e3fca0c7c18f1ff5099e1338483041e3fc2241c18f1ff10d6e1748fb306b63ea2174c2e91f79120623d8fb106b63e9a23dc2e91f750dae18a8faf06b63e9218ac2e91f710996132835d1e6509961688f4084c7098c1ae8f3084c70b4479f426184c20d74796426185a23cea127c24f04c2070472a426186d2398a127c3671ce10906120824f0382394a127c3691cc109061b38e6e847f08fc12081c11ca109061b48e5e847f0d9c7364235846a08fc0e08e4e847f0da472e423586ce39aa115c26504560ddc70d422b81aa38a2110c26304420ddc70c422181aa389a0f1c26103c60ddc70b41e381aa38920f0c24f03c20ddc70a41e181aa388a0e8c1d1048205f4694823483a30d4c6aa4193832608fc11582211a4d064e1a98d5282bf078c18a819303c2057c0e8836a809718c40258b3488f30eac5d383ac88cb0ebc5bc83a888af16245a3444b8fd62cea221c0bb10d910d65068b44886728545a2442f941e2d12216ca0b168910a63738b34884b20a459e4421817609d217ac2f5167d104e058802e85e70bcc59f4411894a2d120fac1f51671077e0ef8b3683b3076459b41d583aa2cda0edc1db166d07760ee8b36880b02e439e431986322d0217bc2f7167d0fee07c8b0e86430c845a043f1862e2d021f2cab7168d0f865588b4687bb2ae45a343bb95662d1a1b6c0b30ce9088e4158b3c83cb209c59e404b80962cfa0bec22302fa341c67f8cfd06da05f4683812519fa33fc684871919d233b40f2436d82862cd20bec36d07760f741b68cbf02fa336c66081e3062a064c0f0815f06d607446298b6918a90f761b68cd503c90eee66981e599b207920ebc1d7166d) (ReplayFast.packedGroup 6 0x2ce410a8061034a0bf40d98b3683a307446c188710cde35746ad8b951b0924ee429893a93bf24ac59c49db8f5a2cf24ecc9071679243e4878b4092eb25d459e49d78d9e2cf22a9cb3f07ea154a36dc6db168d275659e87bb120d273647f857a936f0a3c3ab49af937a2d124a7cb35135e2cdc4a783db116a2cf459d88390d9619ec59f8429009614da0eac1d5166d26be45988b1167a1dfc4888b3a934b09a44d1cb41054e2dc4190499b888a15e24ccc1b1166d265e20e80610d1d25d61118bef03c925a65c881f492b72d0429c806112961c92318cb3f065618c24acc4070b3a255614383849083205c420852312360d72490c3a312411be615586f8832f1cd40cb4953967a1eec41c8690929b2cf4419884f059d21067b48f5f1ee614847c6884092972ea418c427b84f60a443f74037806e00c41d54033808200cc1d549498dc21d2235cc6b906fd251e59a868912e60a223d7c7af166d251609d871c8f1f1e3c7bf484990922cda49fcb4705560eea49dc7ad0ac6153c59b4931968e1f1c34642f589ea0bd459f492b840a01641784925924a249e3d68b3a924b2cec491c8370f91245e10a8916909b214c42649218bbe022a48dc2b71f0d246605086b4922f05940d247db80c2095c3ed49138b5a2d42488c8370e8e10923edc4230fb5243e02c832b0d79242e03085b5039a02ac27e83a0920f20e421249058cb6199c476cce90db2335245dc01b114b006400e85988c432cec31088a387121d72450c87f0475226e3758e9691330e8436a46ab8b6a1aaa443c0c5110d225e36187f6912b196c1a948899d5a21ea443c0a702692216264824091031324271487f8f46089a43dc7931da107460e8879890e305ec3cc486d9b1e1e52433c5bd15fa2d12430c7df1679216e2638b3c8f57209459e42f785ee2cfa36cc84316791856475861489bf26b436c402f818e00ba184c30909bd1e3e3d58f8085a70b4c3c74857835e06b4045478f835e1e3a426c7ad106121061b58840909307745b281da908f05f43ca484390a62092420c35b06ba0e6e3d1839b044e1e8411d47df8f5a131a318c0430ee114167bb86310a063d747aa830b0a091ebe10187de8db31ebc36c482b9cea2cfc5a08e8b071e1f4a410cd5d166e2ce46b885a910411dce59b80470ee5209e6fb8220904b1eb441c82ce8c2b19fc30a41cd84ae0732410c3530f51011601a80450751207e0238b3e8c2b1ec430a481b8f5236da40cc7a90a0d0c4e1478312902f0e6c3d0480b8f6a1e6a3fecb4105320c941534313875e0eac14c83128fef37cc0f145059f160dac28247ef853e10822e3c5c70f351fb606880a702590b3622786d7059a1e3a3efc24303b11b663ad86d88e3b0284369403b958a1c72017c03b005d1f6e05586b48fb30e3c73947d3893a145a3e8cb3d0efe1eec21247c9967a1dfc21245c79d162d0459f8e75071e171a3dfc97308511ed67458b411cfe3a4c31b47ab944628945a94521968a3da47b985208c631dbc31845178e12145a16ac70905a9188665f87610c41196e65f865a8f531d8417547a78ec204846d38dbc8f471dbc15947a18ede0b2a3cdc7091d7d1e663b08da48f2b1d846d147938e123b023c8c03d01a600ba3c7c03d00b514163b785050c311e361a3871a8f1729843bf8a4c8f132cdc023877485e72ea41794781858626341d34775966e05c43b9c51b03ad158e42987ad0ac51dc659f851b05e51dbe3b78b451fa62bf47ea476f9fa616f47ea47699b9a0dd23b2c215059d1d8e0d98b388ec3366425f8d9a8ebf053409742f780860cac17b475d8a26125a025c04b009b013459b4757875a2df41d746799682108c03086788ea3025436084428cf32d0429882c907e1199e65f86670cf11d260b3895e8e8f1edc3dc80948ccf199c32d86438c8633a23a0c2a50b761a2a39fc3b9014211e239dc1e31bba37ca39cc17109111cd61be80370709078e38681e2892f1c3424b42218e1a0882264c70d0991016e069805b082514867c38f8906163d542904725968214e438fc06107e11c763d985e689bf1b8c26f8a508e370d2c1f047178b3e16541f247158e3e1c94172470d9c02091c6ff417b82f635c46bc47099d6e0d2c75a46e38dc62d022efc1b70bbd19f633e836c8dfb2d143078539054a2eec20846fb82ce0e4a37ccaf10f662b0c2ee464783460692263c85303c9131626384c51ba637546e58b991b7d13f60088017038e0a7c20c83a4847f191c1e341e383c608fa0e8c1d11b2105ee0bd8d92878f0f1c27e424f878e3d8a120c2410b2e093c74346eb84823a0a372c2411d011b8e2a08b38848f1b8c59d884d048e2cd2371cb3710922cea2efc0c70bbd173e02d85ce890712bc24146e1916622c404a46db95de0f72326cf0f0c991b663a384048daf1134227808a8dab10741f646d382662db409a461d8c3a19622e7c0c7035e173a338c6451e1619c2368c83f0d9f088c5f984248d9b0adc1728b448ce7147c33946cb967a22c445986c9012a1f0c21246c9916205ca363c6c1012a22c44ae46c58cf61ec435f46c39b7e0e246e38ddc8cf32cd466a86788d8323cc47b80948d7f23dc34e836c86eb378c1ba8dbf1b8d1af65a0818317460bb21c9c97312bd0bde59f82f9173a0bda1b8c40b12e60dc459f437986f20e4c04d46bb878e3d8235ccb9d0701))) (q (ReplayFast.packedGroup 6 0x241659a802f08122b8c13e885713c62b22420cb191682065c5a38b3f0e4e1eb44ec878702ce1eac10a8973166e2a5c41c842300c228ac42082d30fda0d6c13e8171140a14bc04d80a1154a265c506894e90831a2459b883900961ae639387ad13b21e1c0b382f70d7222d44588aa50ffa208c29d87f3153120ae6ae8d71112a27ea393c7b70ce71e144ec463190a61eb45048b0e85ef27641c9878702cd065e17b8b370f761dfc4ec81968147028c1dc83a8832f0bdc59b8837032e0d763bf8b41166a21343ed42f78f760d7441c82f70c3b06cc21242f785ee0d744ea42f785ee065c12b861d05f30d0c5a084190f761e143c38a2f06d60c4c5a289bd103d0bde30e8b41032e006c17c82f70c430dac4d74309858e010c19583f5050e28ac17f42f996820be217bc9df0dc60c2452582f68c3b0d743dd89d906ba1eec0cb8257152e2d043c28787055629844de881f05f228f43c28787055628bc3dd8a0313fe0b0c056895d139a1b2217ccb3f0f0a1e1c1558043065618c41438a2b150e0be21b5c4190a720a94588435d96822cd43b8435b853226920cbc7d116822c6436c806106b610643dd8b21137a2ae45788839166e2a5c16789d9042a1e143c387ed0df20aac4988717167e0b340cb435b9aba19bc58c884714ea296c6b88f0316422ae417387bb137a2bc43c68ec510722cdc2d48b411b7e3e4c76c8de90db20b3c4ec8905163e209c67488550f0a1e1c7b488950df20aac40d8e751eaa1a9c44b8a770ee22afc56d82d519a63b942758efb0c3a193435d8f770a06171c0a286711eba21040c98f730ce60dac28e835b10562284310881719fe33f41ae87230e4e3e1a58fc7bb152e27643c28787163e0aac2bb4b21968a2a4c59f4b1f8a720184211873f0bc614ec4a94b19966a2c5e59b8b1596821dc24ffc347051e0ea2017c1af005d1dc659f804708120a1c4ff8ba90ee12c3e3498b0f150a2cda588c9df136d2a160d98974933326645424b0f8efe25d213dc347002e113413d4b0d85b617644cd4b0589361c92162cb4515f60b144488433086a05943234b0187ea0b1c44c4af9952200ac0964197967e0b1c0cb4ae3881202345484adb9cfa2aa2530cb450b76298256ac0ab073e1d7c4f34ac9966e05c454a852f051d2ae6474803a955329e45404a0584022812552c21501421ad41c38149128d012e023804b0f7d2a8e227873895331a8c2254a978366276254ac2870b2a0e12549cb41054a108c4ad4a91850e16541be449b89361284519482382e6208c33e47278e2a1b34393878e951b222431c887a93f737a459c8b370b52211c40d89fb14f52a2659b850b13c52a1e45a840b07ae257a542c4450a112a0e2ec895c950321ec50ace8b1d25199e333886d1ae22852519ca33167129ee59d83890e75141612785048cf32d04152867894c329845a2465b8cb621b46b8889494d729cc53a84c514b629aa501ca03167121ee757887a94371bac50d4a798dd63a6253bc6e5143529d64388dba94e721c43d346678cce120a32dc65b0905065e0cb8b3e84f7005413d45098592142213ec29104f91b463688b38947b28f45a347d18fa22cf2536c153075124166b881d1108e29046f48885104e24145324a6b904e2212532cdbb1b6e1da2530c1910df9296e6df8389140d29063d38dbb098928f64de8930933324944cc47d1906e1f42323c1a30dc62ce40fa8b910c8d285e50b8b409473060414748419eaa3d740c9836b06b621044504a35876a1ada2a9cb3d0efe154a368c0610571154e59e86d0832f146c143873907ea154c1398196946725a40d24a319d162d0450d84e90fb21b92501ca030b6a0d1c1894a2f94062ce2516c8910ea128ae28d8a1f8efe2cda50dc4e71d163a5a50bc0610a620fc250ac66706a52836030841d0d6926965a08021004626923dfc7bf166910d65a2842f181e10d2504cb3d10a60b3a503cdcb1bc10bde45a82f6936f0d0c4db49a588322692502c18103f91ae609389731166059c4b14037851e026c01b86b89407061410089f28db71b6c5a34a0192c230144af44df8f0a137a323c6e30c8d26965a082c713491d7e02a875e93ff2cfc20480470a6d1426284853109fd0dbe143836e92931e144a4494f929e259a318cb3f050e18c24fdcdab1676124c482c905104127de59c855113e509f636b808b04ee09f43f749f396720c745b881fc8db72bbc36d8bf107c1279e2da80ab04ae0c4409780330135207e2da855b05562d1a17ac9270efe2cdc17a8b39103e18061a58347168e172c1a483450072022c2aa8a4710ce2d0449886fc85eb2ce43bf8b371492291c285876313c6276c40f834b0ab218044f38b39148e207c1a583470b96219c17a89eb92620c124f3c09b011e19dc1438b3e8c030d2c300481f8efe2ce459b87630a16278c4ed828f148e29243c38785103e1dfc59c8b370ec6142c4f189db051e291c52487870f0a279c070c2ab168e16542f686b701c2026c4f5877f166e27c6429854c93d725144f4c4231681279e2ac85ed0c01207e4f285ed0d6e1abc20684030b32207c3d781d503b20bd423a82070c02011636082ab168e2d044898457008a0a5c2ea8b509227168c48949e58b3e165449f49db8efe2cdc59c8b3b13b61d8c10288bb048e2d0402c82b90ec9278e59b8177040221224f0c425059e) (q (ReplayFast.packedGroup 6 0x38ba3a9cb2f0ea5193e599864e8c972ccc32546499666192231dcb2f0c750aa659882a881272cb40494865968214ac431c2a5062d217e059867f11d619d242ec80d101e204440980af11aa23645a94195966205940ca4841811a021a005c9c913960252004c00b16520022415cb1b00151e06589800a8edb2c0c005476b951e002a3b3c9a100151cde4cf800a8d9726740054007913e001a359c89d000d000e43580028d6321a400146ad90ca000a354c863000519b642f800a8cd7217400546698eda001a332c76b000d198e3b380068cc31cdc001465f8d66001a32ec6b1000d18c635680068c3f1aa4003461b8cda001a309c66b000d184633480068c1b1994003460b8cc6001a304c661000d181e32f80068c0b197400346038c3e000a2ffc61b000500160038613000917ee0038611000917e6003860d000917d6003860b000900060018609000117ce0018607000117be0018605000117ae0018603000117a600185ff0001173600485fb0015172600485f9001517162fa80088b8717cc004454b8bde00222a4c5eb001114de2f480088a4f173400444378b920022218c5c50011102e2e1800886f3152c00442c18a92002215ec43700110aee218800885630b0400242af857a001214bc2bb000909c6158800484df0abc002426d84e200020d3c26f000106861368000833f069c002419b834200120b1c19f000905860cd800482bb058c000415b82c200020acc15d000102de0ad8000816b05640004085816e0012041c0b500090206042800080ff020c000407381020002037c07f000101b6039800480d701bc002406980da0012033c06b000901960348004807b019c002403580ca001200fc005003e001a009c0010026000a016cb3b052e2d0459e803d005a0de42ec803486f32ce41b8802d167e144401e82c904ba117c230804b006b00d41b8cb370c9900d659a8b3f16720dbc016853110720b2401a852705e72bec36287ad13ae1eac0b989e10f0e085444881650d8e01841bc82c31609012e1a78b00807b00d41ce8526806b2cec01a402d96762cd42a98b3d006a18c429b8b3516721b143d68527073a2cfc59b851b152e2d04143859515461b6c3c2878702e602ec430877100c200b405d8b3f0f2209cc1fa83a1083a022c0258af8805b2804363840b05860bcc01e826b011600b41b84537966a1b1441c86ca80972cd441c8b3f0d12012c179c2870a360bcc29b4631966a2cf441c83bf0a4e269c01a8b3f16722d043d686c509be1b843c58b3700c218c424dca0112da1b6c3c381730d8e0b0c4c58771129a126c1624771842a1eaa36dcb35167a20e44eb463196822ce459e803500c22cd43d68527134e1b1426f86e10f162cdc54b82f515f620e41df8b3f00fb0b1c20e89d90f5625343c38173042a21541b986c1112218c43718917160a10d41628a1900f918c644889a70f162cdc59c8a5313a62c142194035967a00d459c449b8936256a1dfcacf0c6101f603d807d077d18c64be8a5d07f5149e5a28b3f08ff2a4c59c43bf850625b44b3402d805600b40964297852e2cf21cecb4711ea26f436d4379948e290c21642c593660b121b9ca2d01290dbe3938b3c85eb269c52b8a7d14a50a5e58a8197966e08fa01ac0350fa22d0459b836f0ee100d611f8035032e0dbc1ce87ad05ea216a01acb47073a2cfc4158b410c2a065c59b81b106de142c02387af10a61eb4544853113320b242ea85d10ce218c442d890f0a9a102c1b98c010a4e081c1bc8a4902e6291c3b9828d077e2a0c22183270c8211d423f81bf12260a5c01a87809057065c3c4cb37168e19e65868b408ce318543d6885b0cb625221cecb3f032e2d1c1ce899916810e760cb836f168e1eb427884fb167e27a41ce80c5166e173c0d88b410cce09f410a854d0f110e761b78197128a0e72333cb41073a018448c439d966e06c4544850b1682285c14f806105320e7429d8887109205c4490436f832e0dbc5a28679167d0dbe5a0836f0c9b154c59a436f966a0dbc2e3cb470f7627643938787055628f21b7cb350e4e20e44eb87ab166e108c59a819714920d1c0d882150a620cfc03081f70da2080c1038787161a1bec2ca828f167e09664ac8a950802244c2328299006d065e0cb823f8f5a248a0cbc23f16820dbc3ed8b37032e2d1c4208253868e165451a85b501461eb4429893b0a9a16644f18a2f0a2a14641298259046e29b211fc197168e0d1c1b78b41047e14163a08b44847f2cd44218cd31082065c5a3836f16823f047c98ce9150e3c0c6f48d5d0cde29cc3338a75098a39d44408b37068e1d047b482e71d8a16a476c8d711056225440d8769104e286c56d82d51dca13ac77d864d047e141433885c702892a1e59b8197168e0d1c1b78a399682108c355855104ae0184485818b035a07f2420c84110862c624fdcb470f5a2a5c1a38ad486df0dbc58b88618db22cd232dc78710c10dbe59f8197168e21041a38b371682146c13d890510820b9c76c8e8b1aba19bc674865b14ea296c6f48827166e16a43d68d71112a206c44b889b16823b145468ee51df62cfc0cb8b4715263da45a28a6b14620b5427583891b7e3f047c989d9152e1eac10a89fb06131654211806106de0b4c18487ed13ee28e413e49fb9e06193411f85050ce226be0a2880b134b1d744a7cdab1031) (ReplayFast.packedGroup 6 0x230c30888ca974f18ac38986ec97471a6c1b64ba182ca10b25cfc6130c221ba2067c0cd019e022a5cec759100d2e6e52c8a528edb1db45a94b9983ca2fa416746258c4e18925cac1b501152e4e20d80c907d91de63be877901292e36220843f01152e2e0c68b5893770e844dd473d8ef21cf2563c759158d1f963a587e4970f21dc22146958d2a20445c2c80917ce20125c1c59f0b2a24d2105c20b04220a3a5c0c17f16692d2e2238b4a96ff154429d808f057d2df601c80cf035e104a570cae1168d2dee0bb81dc9647214c4184b0b968e16d42bf8b09843a086c0454aff84fe108256cc21503c92ace4288833059d2a3e0458171089e086c545c18b16b1116e22d8459011526ee20d83ec8b17113c2ca858a85f70bec5a24993937226ec04a490385ce3bea085cb3502162dcc0824841811e041a3f5cec91dc5035606a8e8e86ef39e474a43699bb237d2125c24b1b3d087e10f8d7a86cf087c6ba423583c22c8c76f41e183c20ddc76541e183820da475e41c183760d9c75341bb81aa070474840d58376078411a80d51c8106ee0dd8e7a83c31f040f08ab31c0d1f063e08a8f1be11f0624a87eb1bb5125613384951b891cc6059801304d62102352c2c3132519d647d867b01661f0434d86748caf2a2c32b465395fe240a2e0caff0d491516585865289b72c2456c425f96121cc2128c25f04a10ba62a284da812f170404b42b585d20ad2252c2e909492cce59984a496f33dec7c84b779efa3e3a5bacf7b1f1d2dae7758f0096d33ba47804b679dd63bfa5b1cec31dad2d8674e8eb0845737f41154b5f9b9e37925aecda91b79063e7f1818e96b73f8c7f442e99f3e0ba2599cf9d05d111ee7cd847a965f3e6423d43159f2a0c52591cec706ef3ae41b4cea306cf3a340e0ce77037703540dd83671c7a0704726436786d2396a0ddc3671cd1035655981bb01aa380c1bb8e1281ab03547104ab39bda2a3e6eb87eb9b8212566d7849485d30ba47d98b231f5111ee23d8fb116463e9a18ac3151f5e2c8c7d2416b817206e40c5816a8fd32d142d88b2e84eb02ec13a4681817211040b8816a86c70d8c34040878166031405280868b132d1c2ca85888e5b1cb45a3473d81721cf23e5c4b7151d155e059808d0692021a292c0b30f9504460888ab28977149407684bb0662155a09bc7b910bd01960368065026d161e59d87eb17a61fa20d5c0c1096e061c10081770355160e5a38587176a160a575caeb0269030e05f80c2960f161c5a3457f8afe2d1a251c4a316891f9e3f38b3a8fcb1f9459d4a1381ee2c1a2f8ca13168903e607c85f0820f041c59a46e98dd22cd2350c0ad16661a825acc0b902d510e607384388eef03043bb4b578166021a080c1011669042e0858b348207040c59a4105820a2cd2084c109166907e60fc8b38895b12b45a244ab89562d12254c4a916892c7606081aa80f302f403c479d8f3a2cda55ac111163920be4178b3c8fc71f8c59d4935956a2d1a2c0c581168d17de08885f6898312ec2608b508093012431a8b368b773bb449a8eee82d32d142dd8b45032205a25aacb3510721a241444b4f967206e40c581a4969b25745fe8962969711240454a5194a22ffc5254b49967620443f34b4392f22c3c4af88ad01292cfe45a82db12bd2cc659a810316fe0402299c53316812cbe15284ac965b085459c853900c2069252bc18d1671256e55f8abd16a524b65a38a5716a62af455a4929925a24a45a947838d3e256a3bdc77b0f06025231ecb090c79129e2538b448c4b02c43124b2b96761fac5f287e696531d644078802964f04c45bc8136964b3a7c19e8ea096473e845348fa283f7061c10081fa964333f467f87290e4602ba58dc0bf01352ade5a38ac30f662ada13ac29f05b209d2340c67b0cfe1a0459a859507f209fc1be4ab18fd22cea266cf7f099a3e023f0c7e1167516162c28b46936b2d1c57789bd15611e7e4d989b501290c5e3cf8b3680bb017418b4b198e2602ba376c6ed16692c5e25a84b701352c56230845f0115237646988dd015d2c4e2ca84450b151c863908b5293bb167c14689dd09152a3e0bb89c68e5b0d1c547472b8e561cb45a941f396722d0418d853105720c5c0f98271009e026a588c8a701292c3e47e88a712bd24e647f895e905b2cf442987c7105920a641f8828926b24e449a80ae960b27044df8094960722a44614ae1887a2b2252bcae114ad1d1659c81fd171e0a2a39ec7450e79283e5a28aef11aa283a2c4c4450b112c0612b813695db0d1c2c24aeb96ee04c2574c4450b010ab62a282ac86372d04298831a95bb2ba456e8b5295bf22ac4614ac98b2a1622508ca1116892b1e407880895672ba442c8b1c8ccb2cdc3cf86650f392a3e2ca8582833315140cc4a878a562d123e6c7cf0f9a0252541c8d5156129b64558960945b23ec5164a5795da2d4a505cb45137a2bc45054a2d91f2025250cc65d0cd202ba4e9cadf15d62d4a4e3c48d1742123a4e2cb35107e25f24d0cb3d0efe20ba3e5c8ff0f9619d24cfc4a9174e12aa4cec583168d266643a88c292fb2cd44bc86e692b72bcc3ff49498322128a48ccac51565243e05c87430ef61cf246ccac5158e0df246ac9c5138e025244fc43d0b1522761b1836501151bbe3778b34912b04ec09e809a90d72384472809490d3023408141bb8376)))) (q (q (ReplayFast.packedGroup 6 0x314423a84aa8337025461b8b7312f60dfc4af88b516762d0459e8ac3050a2a7c5cc8837042a109459c82fd0a6231740cd809a986f0e04048836d015a2f4634e83aa968722445e84a9f966e06d42858171138e2d640b1809b007e076c29d8b3880d7056c05c85d9167a157c2b885750ae617a46318aa1153e2a6c0358c63107b2b1459d406b915a2d0c4af8b3512f60e1459d8ac318aa2cdc0b88285036a142c5ac89c702ca295c0b185f1013614cc01f806b107a30da631c15b167a15c42b385750ae62cec3dd8c55166e06d40b88c6316b223d4553816514ae10bc633cb41037e108c1d74c558bd617a462a8b3c98cb214c3ff4c6396b22aec62b4c61967231742804c5f842a0b0c62ecb411672016429882ed00520ae262dc8391675313659e8c4d02e22cec33f8c55166d20f641e8b3a970320e43448428812302445c04c59967a314c62bc5551671315641b87790849314e3dd8ac51575314652b8b58989f06342514c4d82ea05c459b8b3b106e1eec56287e2989702f4057415b82b6312659c8c3f8a622d02108c8910885056e10885d10baa15c42ba815a89bb224426e419b98822d640cd8b6d967207e45b6831c970f085419f489392f2257a280c06103e513964538b8689bb224c251415b82b605b60dc8b3882b7056c59e8b5902da086659e8217841e2cf43bf8425188905b659b816d16761eec26e82170432054a26ecb3d18920b3c41c8c3f0d25056e59e8b3b02b620dc272415b967a1eec0ad80b5076a2cdc26e883d059e085459c853b0302076c626828a89cb2cf43bf87c7084913760ad80b500d60774027828e84232cf42e885d509ca13742858b37042214046228c4b173114060a98500989b00d41474c4b9892082c59c4c49842a0c72623c0ad026931163dd8b3a955f2cf410a87c71731084659d850b166e31041478b3d0f760844280477d967a2abc155877d0849271659e88370f762cd44e289790cf610945878778988725ec4b7837c9883060459c4c3f807e2cd218fc257034908460a98b3d1732085459c8211063d271659a862f138905b60b6828e987b26a45778aba98770b3c10a81fc98732cd441b883d166e00fc0824c37966e0b3c59c8215040a076c05a831c97df02ac0974b198276028409941038206021408247118e222c6246cc8d9050d2d760eb819b03b12ba64bc8960950704fc0a08b5093070ac404d45578152155a30bcb470b2a2ba2031c06316810ace7b58b7516660acc7bb8f8b165e185a4bfcb4715e22a0a3c1c5e10451165e4bd82c307aa259229ecb39030e08040fc44f9818202ba277c97f13062d4a1c8c39117dd0c561c887830a7a3abc7608ea909f10b2e1c882ca85a31e0c27742618a7a1e0c130421f87220c520d4c78305a1057e0af81a9043d07860af85970352078476e41bb8352165c0af81ba81ab057c0d4859701a914360d4815f0a1912560d4815f092908d60af8597035208d20e0c15f0352165c0e08eba86cf057c0d483668f8306a40af87c0849706a40af824a847b06a40af823c845306a40af8228824b06a40af812484cf06a40af82671b9104860908b5c96670e4459942b587220ad2252c391094911ee1c8847a965f0e4459742638f06098a132c78304c904264c183fa80d7075c03581dc820f04245b28106986b0d0c14782be9867291c2124c31968e1f1c57983e0985f0fe415f4c2d908a1e72615c15f035235c41254c2984d20a6c1904c2792de257a31cce8b16823ab475786388c6f14f43c18f551d162d0473f8e931d5e3b047688ee51df63c3c1318f4f1ec230947ae8f4d05a23c2c77b8ee11d9a3afc31b4c2587223de40c98503094a2cbc30c4c2390022fb43ff4bdf90a61f145ef4c2188320d0c1d24c1f85860fc22a0c5310a8222ac5d2ca5f14a5083e41b8b3a82bf057c5d28b350c66083a3c1cf191e2e1e0c4c28b34983b14ac27f4c1b968a0a9429584a298332aac553842c95c32d1c2d88ae0982f100c2068b5096f708045bd45fd92f617f2446c86f111a110a359c6b30be130561528419075d304e07880e906f9302e5a388f518132d1c5d3caf3126905fe0bf868907051c4e59a87130c562e9c5e7cbcf0dd12e9e5d38b34980705fc34482be98032fe45e787e497fb14b427f47e59676203c3f24bf99676203c3a58ab097ef09fc5fb4007918a001c46146698fc619a43f34bf785421082359c6b3085913e675f8ed31dca13e204ec3330135022604e808897df3de428182cb03252fae7b98f8697d32d140c384b7133d2f966b8835297c7167407c4be189660bea5efc6990ffd2f76047853a974b083c024815e87933bb41e48eee894f2d142538ba509552f6e055812c97b316f42d8893497af36b46da4bd3968a3a7c5928301162e12b25e8c1bf075d2f3615184a2979321d42214bb585ba0b5c0454b9f84fe022a3c1cf17081e3c62259c4b3173d198e579869f0f06198c40244f996d6240c2778f0f09f2098c5da4bc5901a2f125e3cbc716892e764078b9c978f0a8c17d4bc590262d4a044c08916ad2f0e059808a9773017c5be4bb786f22d425dacb751e9e0b2c7b08f771f150f461e8809a85972ccc59782b309022d6c165818e973f12c45a84687902202ba316c67f06d9186e343890c8c272cd431588c5173e184c5e786ec862f18b4462861b062d2ec652f8ba99106) (q (ReplayFast.packedGroup 6 0x2bf42d8842c964721d40b3844291b70aac4ae455d90a61572318c1731645001e318800684273e1c23d420d841a084c14748b392de23a44b3478191662932318c6e90c6210a23b6c7810ed919665a383bb17ea0f721e3ce9f1d42236a168c2d1078d099613283c68c8b099432c41a983523bcc78641a983521912131cf1104c51ef63de877f106e2c8a0f9cc5d03e529162f98a448ae317bc2b8434d85ae0d345fb4b8791d2314a566c98115992a862f98aa096f720e461c4b7396f62cda57fcc0116752ace5598b3c8c5b1ee431649c3937a2d1c4e18ac88e6310fc1518afe801b00343984ad78b3e2b5a5abc8f71745056e26b815a907b111c1a2827f04e9115622a883c81270244049484190822cd2596c343182919fe3d8867e96272b1449a445388a611540454b118f760eea583c42101152b36344888315a62432556cf0f04c52aae22e89bd0b012a9e5a388e3158a1ecc604442f91c610ba003c007015d2a862f588e1112229121fdcad107f510be0058ac50f6610ba2aacb3b0aaa1f8a33fc67f0d7d2a7e168865880c7018c59c4a878c8a3c2c0d4496392c60e1a537ccff029233f252bcacd07f5147e74f851f1d4129163cf887990f2110a19bcea11d3e0cdc5a0433b866e0cec5a8451f86762d02130c51f04c1289e21180610269273e7af8c24938b2d442948207051522b64568b1093732cf4167821510a62ce4030812e92c7018459c4909968e16045d98b068fc32cf44278835059d1e0e3c289c114951d3e0a18723166906265a284b70312129a2ffc7b10d3a15ea083c107166915c6435862c8aab2fb43f04533855e026a260cb370c5e30b225ccb3519aa1e0a0fdc1fb1671123e00588b108850e4e52b8b2c85fb04fc0a084c111290a5e1a385b51625083e47a81b5931a2d320cdc29f068a2bfa0bcc8e9184d05d6474839282df05e43a78b3682db029c5ab416b818a031c045415b897213545a2809b144e312a05bc2a508c901ae0b6815b0abe15cc0cd806b016a02dc59e8c4502de31340b886b7166e2ce404d8b991682085402c860e80d7066c2b985710abe176459e815b02da3114035857502d605b40ad855f0ae2159c2ba857302ea2cec59e8c4501720aac62a8b37036a2d6452b88e90d5e05940da88f5154e319c2328c1904de14cc14b83a9168105ae2ff848f167a083c59e84250ef20bf459c816b0aaa2d62247cb370a16123c26a8a9e8efb0a641d7460f8a6206922ffc0b9167a23a435b8a9f041e1df2280c83b14de0fea14bc165015a02ac62087ff170e026a0bac1750ae215d45508ac3167505d60cd85730ace15c42af85d9167a056c0b68c450aea2aac5a682c302ea22d428085ff0ae615d42b385710abe176459e815b02da31140cd8aab169a0b0c0ba88b50a022a1c59b850b0912123c14b8a9e8a032d0459e80b7016a14044d48c1a8a0305bc62686b7153e026c62e8215173105d62ec8b3d15562a742b9855f02b631144af896f0f9a02440ba85730ae2157c0ad816d00d615d44e786b70a0117fe4d489c4833715cc2b385710abe176459e815b02da31142ba88fd114e2c3c5a6896f0f9a1abc048828d03362a744dc86b702ea14065438a9e83370b0c2218b4103362d0c52b8b4482db056c2ec8b3d0abe15c42b385750ae6311459e8b3502da316c0b88425143d05b659e8b3502da291405c8b5902ca316c62b82cf0bfe2ce410a8a57012206044bc850111ea23a43be846518ce0dfc59b842d04de14cc30745ff966a02e4212897912fa14042ff82aa8c1f0cfc04d45019682257c45a8963058605b41678b39042a14044b1895f05862422035c5d900d629142b985750ae2157c2ec815b00d6183c5438b37036a142c5ac8b371672295c0c08b451352123c2448297013614ec01f81da948b2cd45558a4511252a1e5568aab02b617642af85710ace15d42b98b3b16e631545438091167a20dc33f8b4d17321094357838116720bf4142897b16b2257c0c088b518be026a5b9cb7306da2d3405682c317a12dce62a8a8791aa27165a2883d167105ae59c81b916b205940b58b3d17be2d345cc82c3042a2714056836d01221f344af88b51682317c28049c585862d0403086b4907b06e45c547cd92f625bc1c0460f955a2aac54e8b3d09ba25ec4b78381012205d226ec8ab12bd05d659d817102ea2cdc41b87e289571f1c217caf31575066e63384dd11222a1a035c19b166a1764035815b0ae2159c2ba8573085e12ac59b8170885f05b45ac8c5118ae2d145ac816501720aac59e842f037e119444887cd012a1a742bd8b3a89572cec4e2419b80d6056c2ec855f0ae2159c2b9819b107a12ac5b98b3b167a1eec05b80b9055605bc0b88b37106e1d3c5cc82150c1e1f8c04882850702026c4bd890912bd2dce0cd806b01720aac2b88575154305b459e8c510d4e2d12484c8b518b912ae05c806b0556056c2af85710aea15cc35784ab0ae6157c0ad86af00d6176459e896f161e1f3462644ab89562cea307cb39167a1eec3a7883701720aac05a87e30cfe0254458895f1212110c5a1860f168120f605c85d900d60aac1618b4c895731645ac816c83371764035815b0abe15c42b385750ae62a8441e80b905562d34161819b169a0b0c59e88a7161e25ec1c2828d1676110c5618285153e083c2128b3905fa2d0c5a28a570a5a) (ReplayFast.packedGroup 6 0x19bc0bd81210f3236ac6dc84c519a608a45e887951b6a1da41158de91bee08841208f691db22cdc7c98dbf0d860e243f98df3188a2ce46b8882103c6146c16085190b52141c3758e730a2639f424b86391d321e4c273870d0f6a1e6c7698ee516d6240c3228b750b8a106c59b85c3084a1d8c1f586e3025a04cc0f48b71029e15b42a1824904a2151a2e2cc8708ae0b2c2e28f8b1eee1aec1318b9319860702336cb3b167a1eb459d8b3513022d543718b3b10721a24412866d10aa22ac5298a6314b22f7c3b38c8e998733f40a8c14f02a12f263c28173189e2f22359c6870fea1fc43594cc1960a294265fcac50d4d32f634a8b9d015d32ee7aa831497bf2f7c59d457f968e0d642bf4cb98182312a0b6c08d02d92c6e7bf8f8105ca135c26a8b1a84371b5c10d4cb7835a086a65ac257025932ce05582570d691bde3b3882b0dee1a92658c4d5092132be7bb87090a063d747aa830b193532b60b8808a8c9f018c3274cab8dae31c22aac2470aa912362468bbd090d32a67bb82630d7518363068428994f05dc5db415b9452056a652cb391ae216a424a4ca39d2628723bbc96f09b914ce20d87768053315c01485328c8736343ca41c7838e190a1b0c3610eed02a61b080a8943b3aa43cd471d8b32225438e490d8092011c46147b18f62217a3bbc0a70749197e32f890c8eb32fdc7c0474b8eb228743a5880f0eed149e2938b1c85530c441d281bf055127464e88a4e974b2e945298a690911250e543839086270d0c18948d79d3e3a841e388d716a513e67768eef0792250c27c4ca195ba2aea64ec6bb1f82327264fc3af18ae260a64ecf7719373e2c64ccb2f0c3105460a88b50992f269c5d24c9598ae09a2649ca6914a51f063e084969283284c4a083ac97ef135426b809a97273b3c77083f385ce3bda14ac35917260ffc1f9841b01922cdc2e7840b17ee2fb45418255048607743698b1916e616640b880a7052a022a648c83310761a4c5a980f717d92a2e12a81308437086c545427584ea022a647c96f191b22ac4b34ad195a22b2c5a9469b8d3618b23ecc0d50382145c3ec4c8b90ea08425fbc3590836102c5fb4b11968e2b1458847c586b20ff45c9455d8f8e1572332cb370c5e299c332467d8f8a19f2306c60d051119f634e867c985711ec30c4c258c66260455ac88311850f161e4809b1dda0f14777499193222ad2109cf5d1f163dcc10986188333066404c4b638c4e10a213ac27704e91dbe24087a08b1b16342c88b5087231dbc1c849cf8ede273a159c76f05651c263b78c24862b1c243b783148c6f1dbc38486368ec31d8465f8c2a85971dbc165470d8e122d8a0afccbf02bd07863848cbf0ec21c340f041bb997e1d840dd40d5997e1d8406a450d997e1d842864495997e1d8424a42358e121d8465f870d04690d9e65f83668f8332fc3b087c0849732fc3b0824a824b32fc09242678ec232fc1334c89930218cc2144c4596563112643cb470b1a168c22b4c85968e115c5cb85809907027c0974b5982e22d62622c7e70b0e167c6224bb7891a2edc218c48908621232205cb470b1a115c205849083831d843848cbf1d16070230cc76f094a1862640c03506450bae3b08cbf06ce0bac311824a98ff169c2db8bec98fb0da40f14c7b968e2b0c588406d94be26c4526403d807a01b43a24c798082009c2994c77968e23a458941218ec236940904a19943231ca106cb47137a0f92105c20b041a054a63ac595168e167c2ac8c11126931ce1448bcb0ddd28663f18a190fcd2a2e0b88a8a98e32d1c2ca834f0b0131be5a383590b6a15fa469cb470bb20d3c30b45859d3e234c750457f968e16142bf4b958d763dda396cb47088a2d1c2da872c836f06dc5ca4635850e31ba026c635009931be2ca8490897305dc0ed423d997e33a42f0823c845332fc11484b895db16d4576474992de1d22636c6e51d2d313e45488af0129190e04580a981520e922c2cbbd0b0908a611481250c852fee5a2845b054a313a202c785080924f65088bfb0be113e61e2893d09f131ae0248047119131a659a813d18b1319e0138c5897e30d1c5cc4baf874a2ebc1d343dd87ba0f825ccc28f0bc60eac050809a96932d245cc422b8e1a08aa0ddc70d0375035638680d483831c340e043dd97e20f72631c09b051e0a041c144f989f2026a343c80f0d0d0a5614a842098bf013c0b081dc87233da45a2824f1eee0e442818f5d05963d541858f8a97bb0e141c0828117b9163e2c7859317d931765a282a50fd2058c2514c5b8b2603e262ccb35007e042a62bc3af01060e922dec5b10b7a0f9231cce990c7124665a388e91231314e5a388f507c12f5e41c883086eb37841ba838917ad31460308b2693a329a44e8845d091131367bf8f8114523022625ce9f1d422c9404e4c45891205be0b78b3a9883058c256405180a2124261cc2470fc52dbe5a0832116de060a61bce9f11ba3a820bcc8ab02f130b65348c27915629324a4cb450a72252260ccae51026200a604cf7f02b63e02600cb4105320ebc15782a686670ccc5a041df806a077a5fbc3ed07fe0fcc5a84869966a022c067886892932d142d98948801b05ac0064bf59682018420e83f097db081c1018b5097bf2d4c4098acb0fcd2f466ae8483166e36346c785a91ade0d4a57bcaf715692e6633480ae9717))) (q (ReplayFast.packedGroup 6 0x269c4df89c108ba2cf43bb842100762cdc37187ad03c6048427380c9083a18e42b88173160a171452780b114d205ec44e81ad02e2077421881e703d1089e0b98c4f149d05ee20e840b02f5078e59e87ad16822ce4294853f16e22d1431689bd168e269c4df89c108ba1ddc210803b166e1b8c2e981e30192107431c857102e60794527821514d204c409f81411506089c2c684cf015115c62f485708c7322bc2b88c4e8a271d6c289462d8dc600ec5a28b3d14a218b431c87b9167518e6371803b168a2cf452887870c5a2cec2b8c69d0ae118b63c2878709a5144e34f8c6488432cf45a2803b0dc622ac59d8b35130220e434485430c4e144c3c1867d09a50a4e14984208c3f225409845c5848e10922c8caa102e5161e3ac8f7e8aff0524641455b9bd21fda2aacddd18f9151e7bf8f81144a3e04172871514461c822a1cb811669145e4648bff1181144e59a85ff0852189c58245078dae160227ec5951211139e4c68c8e89a7313c645809487f7260453183fa899b1ea424943fb90960fea264c8ab131a259a14acb2f0529131e5e88794892f3aac3cd4491842a20ba240c8950da510de29d81da87ff024408343c188ba10f4588439b871237721b4cb391ae216a40e0402980520eba084ca6310960422186c2a519290c0658b80a8858333fc0a68cfc807700ec5a04295856a087c1cd403b807605f629c8b388267108c1b040f983b21a8c2aa40a989222e24245403b96762d1459e803b168e26f4588403b80762d1459e817d02661ddc59d8b3716820d6459c85b50152173c14a845d137a03e214ac6e3099a294210dc851059d078e0a7813782e61f7a07cc7ef161500ee59d8b3d0f5a2cdc3bb813302fa2d141ac812100762ce410d80f908ba106c6438137168205ee064853f0a522dc4541813115b104de59d821b02fa1ddc1ac8b45167a04cc01d80f908ba321c4df8b39166e04840b98b41019214fc2948a83144e02b409b41218a32164416040f99aba19bc0bd81210f3236ac6dc84c51b7e372c59d83891bc208ac10d8ce9024a2f443ca8db50d8637e4110824116722084283836903c61bac5a086e302fa04cc3bb88ab167a294c5348a51166e1d8c064841b168a2cec01d8fc10f5a0e2464b8f551ed23b647c9853f0a522dc407c80c908360d645de82510166029c5e486d3037e14cc2d182c1150503e614a82c7060239cc74f8e8b1cfa2d8431c8e930f263aa4386879b1da63b945b589030c8a37a42898497093a145c5c982630d763ddc28183d705963e2c1e0859101f10b061ff80f9848a03e2128c44f04a1086e5a28b3b167a1eb4429814f043626fc0b981e484372cec59e8b45029e00ec371817d0eee0d644558a5114a62f245318a5916820b0459c8b45167a2cec0a786e314a22d045b8877708322f240df803b02fa04cc1ac8b37089e0c343bb8b3d1676053c3718a51168a0d644558b4108322f245298a5914c62bf410d430d8afe0e94039825085830b0457e8ac88583106410d8b4484a31b5c5da8b7c843706fc42987ad12de259c4c48ab3131e2f145a98805100e2b2c05689fd128102a620c85b5061a0b7416b80a9038e06b410d4227827e0504653889483d32a0c098417d966e1b8c59d8133167a1ddc0be8b45137a2d1c59c87ad0ba60d644d389bf08ba170c5a084190a522dc445582270192293c53484c704a22cec3bb8b3d168a05f44df89bd168e1eb409985c308ba269c59c8b410a52089c26381e9166d094658280b107ce1fbc0f2821518a21fb4128422796822cdc0b9814f03d3032405984190ba60d641f381370b9e1fbc056808b0da605c409f8141150616342d1848b086e0ea20becb3d16761eb43bb8b3b167a04cc59b817d0ab62ce43718a51099a2d020bec1e90dc62cf459d877702662d145888a511156294c5348c971672174c2e18b3707ce05f410a8b410b9e032420d835916e20b0462887ed02e604fc0a086d7017632b45db417d9aba19bc0bd81210f3236ac6dc84c50eee2cec59e8b111bd213245a2817d0f2a36d43b48df7044209043618df303c61bac1c48dbf03d233a409288210a0e144c24b8e7f1d32139c31c87930e1a1ed43cd8ed31db23b945b586e302660d645288cbf1f8222ac64b8f551206191459c8b4116e23a2c2f080c90836294c5348b370b5235c42e985c31ed23e4c1f385cf05822f244128cd50fb22e4c13186bb1eee140c59987a3044e08ec3d08481165e3e2c7bf8f8109ae13544fc89fd112a311c61144cd8ec62c4426680b30c5a086c05685cf09fa2a3a266c4190ec605cc5e480bb037e02a410d85cf151d086e16e821b17690f0659d8b371efe3e042668a2909a6135426b8a830e3a1b4c1238b650142302429d88110d46161a160c0b3026e1b5c05687ef0da60946045813f028205c45db41e98dc62cf459d877702662d14588835914a222ac5298a5914c629a459c8b370ec6174c2e1814f02e62f2443a8b4116e22d0420c81bf10a61a544b783e7054e259c55982cf131e26245e28b5315962b945ce8807100a23744fe80ad18d6284c1d683c11921053e34c862c82671ddc5a28b3b166a26043448b3d107219b422e89bd134e26fc5a38f550852189c582874706da0b3c2ca87fb16762cd44c08b5510720b3c3798ce90d1210a43158b450c3e0b9410a80ad19122d1c1ac8fc11aba) (q (ReplayFast.packedGroup 6 0x9d45a0471f958626d20d3c1a703422ce45a085311682108c38f49b591ea30f2495cb39036214c449542959ed23d7c7b985211f1a0a524b8cbbd168d258e59c853100c22d3a468c963059d1a2e2da868a919f297c56f485d881a25c2381cc0f14991b3e46888cf10b91a16455846512c22cd404787cc8cc712bc59c8d711af22b9232fcdb51b9a0dd2232c8ab15d10eae00f801901420a3c1d54345848e12fc21242a3868a0a8c23240c38772028409d80c283bb29a453381dc89eb0a9462b4479814211e4020812e89e7327c17d439b845212bc6bc86431b6e099c1cd8b3a89c3161c64d446b82e61b3a224c3f90da9111e429866285132cd4342865f0511103e0528cb4869302b409742a7850a14ea0f9cce90bc20d9a0d1cb4106322eb41534175815a1c0c09640f18f8e0f8206bc0f1088a2d1c27b84e1069203d407980eb01ae22ac09e889302ea0d2c15f840f09ea03c406b8979088a2d1c27b834914da0b0c09d81a3155e07ca207cb5d051d035e27984f501e20d2407a80d706862a3c5a0434989ea03c4222843b168a13dc224844709e613841a4846b081e03c438d8445168e2cec3d988ab01e225e449c88fd167a243e0b989068e3722ac44944c989922d1a235cb3b166e117407f856d03ae11b42358b470f66246424786af15e21c6a264c8f51369123e2a88b38881f0d0c4dd4349888a2d1c22484471672103c1a48b3c881f05ac5a0890e869311145a3848f01e1085e4bc88f5099103c60788b3d088a2d1c59a821707f222ac2078449088e2cec3dd8349048e17f42128b0f0b2d26863e38490921f018455784230261165e47f817289db2d1c5778c5286932cd40b5810a81e3085c59a80f116722cf42228b4709ea22ac27b84ed08ba04f409d8349168201842cb8b3a86932ce459e8445168e2cd427b84f509c2117459b856d03ae173c29d8b3b08d62d2c3dd8919069212e435b45978f7620dc62a89a1042a245c0f9890f0556165a452c34b076b0ed4357468d851e1aba10bcb3d0d1a11145a38b35069623fc47e817311d213dc2708b39114a11145a38216914b2cec3dd85c503ae2d74452846b0bd91a362228b4708762d1422e8b3b0f761a3225ccb37051e154425c4a57968a2e3417d49718a322f8a30ccf6b1ebe3dcc7c686188eb73dac3ad8b44894b25c452b447b989e1a6404a418f9ed63d7c7b98f8d094a063c3b7847a97ab16c41528133074523465e288d110b92f4609d8895013a0a6c18c4bbd8b6626725dbcb17095b0a6c256433d8846219204ec33d0139078e43581e280a301442444ba7848e12460308491026109c6176827107e11fbe59a8ba70d690d5e1ab87ee864b02840974321864a0c82412c8e910490fb620c835907d92e9e161841d024d22761fe889d0da92e0612d85f696fb0a6c192832296c7061404d432185320c825a7c257169d259645a896f12c918e60b2863894332d1c3dd89188aff15fc50c4b61968e1f1c5d34b5b80b20bb2589cb470f762c4a1f6c0cf07fa0fb230cc61908f711ec5a28f6b056e2faa221c88b08852c8e0b1819f16d92b965728b118c46190a585cb450b623172583c84f105d10e60a08438900320045f9880295fb1b844b3405784de015c0c1415782ae01e2576c51104b92b962418be510d92b2e46a82108c3f07dc30f400f968a16c40074ac195822d12564c26f00ae0c62560c187096e129a550c26f00ae2dba547c41907d92a2e4d884aa8e7b36ac6da873d1675291649a8c11077508866ee822093db05cc660481d8356026a3ffcb351f0227b44f788030ffe207432484290cba18ac36648ed824a08a4476443388662f9c5084a2598f211e2289cafb0a2528660a6809a93fb011c1fe810493f318ac374420d968e1f1c578820c847b2cd466a823c93a33ab438649c18eba0e2459d49ad968e10f42d8899c91472cec28688a2933f22fc52949418ada1a8c61c45bf93a2292a18ac5bf06291fbe16b87ee927b032c343492f989602fc61b46c39b6a1b0a48dc887011504d6050813491bb330c67f48c9844208aa460cef704c51b5606486d4843b32e461b4087843a021a43fc51d0351212e1228c5a8c3724bc30d480997aa2022412cac10f411f9667f872b19f900ee624803a8e7b124c1cd462797f21f9412380911661063e39e818e8a872cd44c086270a851fee44580ae8fbf04941a947c399523e2a3dac7ad17ad00ee5a0803b02f908ee7af8f731f1a2cbc15a887f0476205c10fc21f12351ea6739849c8f470d1c0a983aa8f4326a4353479b9dce3bea3ccc055162d1e562e78b06893b0ddc24b8e8b09391e4e3a389068bbb2bcc2ee475b849e3ddc15b87599f16140c64c475388122f72007c013001e2fea006c013002a00322aec8a700022c8a247c83f0ab909062f585f3091d08ae115824089c708ac271473d8f462d6a386c7930e191cc63c98ed2844337e4110472194322cd238accab168d1bce5b18b348dd72bb45a346998bd62912336c43b0362142c5fe4249848e0922325c44f196d04862e981208c9331cc59a4639927a2d121a6c43f069918b64cf8b448ae31f0c4d6875b0e79134e1a28730886305bc3a9442180c6192a205c0630c9107a6018802b0125079e01f813d040a015403c41e3960a134a0bdca8315162d4201dcb3b16822ce4294853f16e22d1431689bd168e) (ReplayFast.packedGroup 6 0x227a5d1c9cb001628b45d143558b3e16541aa4be59eaa1aea5f1c59b07a60dea0cfc19f02c627ca08dcb39040a046a1abc27f06ad2f7e1a1856490a321444184a1f9672238450f475b955a2a1c25ec2650eb50bf617e84bd09862a0a5eec6e30d792f462ca8bf717a2271c0bb809a97a30a146584829967a1dfc4144bcd8b2a17b2387c08f0e1d2f2e4bb8bc4978322ac0364937979a2d123bcc8fd11fe2cf43bc893689db13b45a244939b562cec2498bbd91da20823accf770eb1205e40b8ecd043a28725dcc7cb15fe2ede0108010975b03244ae4b9b868e0a3c1d8489f8b62227a316c18d0c592e1e6308b4087cb26fc1f24b6f91561dfc38148b1937e22c45294b6382c607d2219c43316891b0e59d8dab0d852d3e4d88b4e8b7716ec05e83c8895728b42554b5d8a220b2460e45e38b620d1c2f14b4f95860d525a5c3f900212bfe3e583d095db01545934acb82ca101255bc0cb0a75293e1d1825c948f022c5a58b588aaf155c04549eb9682108c152872493cb25bc55a49db8ec61b8c4ef4971968e165421e897083132d142d9843d031126ae614809a8efb3b3477382cb96d62a7c5ba877d0595249e16d840c91b708544ba48af87321ad23cecb4713622ada300c43d07a1123e66a80e519a50f4604d8b1707a1037e59b87630ada123a06cc0d901be0df22e5cb370ef21e722acc925166d10361a7844883ab01c4158848680232cd444a80110135038633d864881af22bc4654045924e1dfc59b80d71672011430040d796721dfc59b8a490a161d8c4f189db008a0d2c1a380e1168e0d0c3c3878503aa2ce4523804506960d1c2e5886701ae27aa0eac09b112a023c05088930202236c12388d1168103861a585fc808b1dfc59c8b370ec6142c4f189db051e291c51f8a490f0e1e14022877f16722cdc3b1850b13c6276c1478a4714921e1c3c280e10ab217b42fe404593ca17b435b86af12f610342018599051a24343d781d503b2035c23a82070bfa0112480c16b113b276459a48798696240231dcb35009218ea0efc1df166d03c65a383af10ce03c23e3cbd116811c6636488788c63293c59c4627858e22721f6c2c707d915fe38c857e84972bfc313410f8f8e18c2032c10f00c90866125821888d711ac59e4317862e2cda2f9c5f31595177647a85dc8233000408c46258bd21892256c9ab09590c861908b40867b0cf45a0496585b625924fec9fd166923861648aec90971034425423b84760a523dac8530f690f964708c8a86ab2d1c1f28c070775021e1aa80868187023c061485d848a2172404c809100d05d610a817491cb0b745dc45df85be177a084cabf021119f6472867c8d37239434d455d8bd61572120c8fd04810f261e48eec90f31e1c0b9878502ce21e2088c98f14fe0442577ca7d1735075e07d81d695d314ec4244ae590fe0e4256fc95b19412aee4d88c7a92232cf43bf8910948b29145a3499b851a02a23bdc00d13351d0e5a585788a433da47af85211ee63e346154119966e1dec533811889830fdc1f78bec87a30a1405443c99dde0f241e8411f8f762b0c1f2411b80b20a2a08cc7430981045e0c6808a80cb04ec08c811f0236045c032484182762102557c3f9011a0df2457cbcb118d077e29d809b03be0a2a312c8af02e61892245c27f0915139e46f84e6914b22945a24a4f85e20c7402c8b628e071c0c5274aa1922e25a2387c3b90701050e0a1870e951f0b0c20c8b4c937726c43c54937967a1eec62a891092672d1c47a8b61181a30c2043c08d010d241e211812e894711744de84a2914b0a6c4a44865978a1eb45c248179dce1fde5b58a9f16ea2ccc450876f165e1df67c58f770d762ab448145978586106c4b04575842a15ce59e87c703c9128e62084a280cb07dc14580650135148e499893716a512b643b82108737225417e84ac843f2d145db809a84330e6c3fb4069902e0a54291821e801b003459b8218806b01a401a812e8abf022c13f8488834f23a414288a4801b003459d405395421abc157805316dd05b659c81b10a5a178c19f80fe801b00345a040ff967214ec04d818716d903b662f828e80d72cd4100853b112a00460478106801b2ce400681a7084605b2006c5d9001a23d45a6400d8a62069c07f8b3d0f7600442ba82c30efa23d44c680611592165c577800d0efa165c4c6898b130e0b0c0d385730abe17442ea806b137a2bbc03088f5167a1eec3538b87011e22ac4a685fd12b60e040768083079a0f4c43286b4801b05ac4de8abb120e02b40068920920f2cf43dd8907042a095c40287d7059d241e0d8861e90cb09545a845978aea069c5a28061058614c4007859710c91df616181a702db00442b985670aea0eac2e7806b074605b22cbc5cf0745069e59e87bb0bb22cd448381a709bb23f42cb41a792f22cf43dd89071492257a07fc1a709ba2d040d38b3912f615cc2af896f0e6a01ac07f44dd966a25e20d3cb3909ba23a42b388f50ae62d0421183ab00d606c4298806101fe2cd44a9853b0aa21df207fc0110ae6157c2ba86af02da0b7c0d340fd81fa03fc0ec44dd8bb2137209ac13b026926d60468106834f15d42e783b9034d13ce046808a853b2d1410082050a760a7427945cf814e00320b6c16b0b9e05b404541a780d6022a008cbc1034e004213ac2150a99004600b8011002a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b34762896e82c32d142088bbf0951013e027816103b52e3e45a82db12c12bde53f8af696fb14e4030841d16f906f60de8b388bef20142fb880286070c0c09a809c89eb16c427a4b0398962d0247ccb4105b627aa41acb4711f230c2386ca150e19086e41a821a96032f94159418383062eac18c40a5814a018444a80c51601260659a863312f217ba0d1c299034522b64568981012900960128c80922f201448b8800802f1cb457f40159682005c00a8bb516052bb609e8aec90db12fc56c4229845221b46b8835282af14ec0ab809a847308dc11c81fc959f0a1c2ca8aae866710745a08b39132e2e1a190c3210666232a311c6430c46049255dc24f195d26de20c801d053226da532c989148325ac4b349b584ae2fba190cb41058e0c82189c20504020c4a4c1c3430bd90f0e5a083a313d50ef629d83bd07862fb2105cb3904162db2464c5b1054a04ca3f7c9730fdd22a62d88423054a2eba02ec2a508462d041d1805d01150d860c684a106c2022a44fc5d9024d072603081c890e3220c4b788ca863b2ce418e828b030e01541474863868630d42b280850135210631a8051130520a66e38220824b049443687a79ae21f7a1cdc39b168905560aa8b348e633abc398470d9d5e1c3224bcead0e6106ee0dd849681ab035424b46e58dca3a620e8c1d11b751d860e887a689071d846db42298452120a257c229095d0496092848283bf077c59c46658cca025206fc77f01bd20865c78b4110c606345da473d802a26d22afc4270abd1cb62858c2c861f0c3c5a2460f8c1e2ce214bc2970e59047e08f8b468ddb2fdc59a4681868e227a331c8411669140656785008c532aec5a345eb835a1a02000c5eb00010f761ee8b468c4b1bb459c45ef8c522cd21f2c8a907c9131e2f58624823317bc08c42eb90520bac66a8229095e21c42638a411042299439e88c885d7158c4148cd5045212bc4388663182220a466a8229095e21c43318a4111920bac39e4c1b931a1b044b348859bd208a425788710cc62904442882718230bac5324a4799d2178413348ed8d8206d2453c8a7095b23cc25648298f5a20a45de42eb9ae22ce467485e105d50dd66f48d7103a236fc52388ed110a198c1ba4a6d92d629b25decd7103a2211c5208de9110a209c5de8a6497cf22ac5f345ff91f617fa1bac375104d2d8e09284ae954328b461843759b76372c1ba415f99d217840af4a479b7e1e9c5af84c5071236b46dc49c1869a033a019c0a1006604ba033c06701351a060c68680892b12544e0473992f22802207c41d081d17de59c821502ca2a822bcc64b176915662bc8558881f0184207411594fe1b3a089c11502262d8c44a455f84b616b42eb85f6856b2cdc0b881ad0e720a9c4244193966e16544f181af0dae157a034cf551eba064c59782b500d2228226bc9e3112912de12a825b111510ce59184d7096e1b8c2194969987222520dbc1b7148d073603081cc8be705bc42441d9967214e40c881d904ae01844b44001800228b42f9468d868e1a32607ced902890c3e2d8830e979f3b141f9c7eb07e526d659a80cf13692c663d68833181d2bae5a3800b12311a563d688530d290a5e00682969293212458c81da80cf019c0138aea8a6b10ac29a85f683b32ce4030853903b10f3e39a809306f90a865a282a112910f2e1e783cb17d91bb60d88023003e006c29680fe89a72d1c50c8c1118ed0b8617084d288a72d142298c1a8c532f3c37645cb966e17ac2f48a710c52172a52aca7d14b22952589c28f01361ecc1d748e3968e238c5894c39803a0a645cd47598d761d62612c6e30515218e5a0841910c52c0e5a0841d0e490fc65a0829f05b20fc243bca5f10ee2c0a58ccc251669183e0d8860e8f3312d425b889508362c9c58c8798985725e449c49098b3e2b0c4844c299b5612525a7c77711d6239c5a74bff97fe2cda291c5231dd92fc65da840c8d8716c45f8455b8ab633a409286c2846736ac32f422f845e08cc0964ae1931221922adc55b19aa08a4361c4c710422b822adcb3b0db10d4e114835281eb03d459343b58ba6175c5a8431f811e0f342018382827304ec050813883b32ce40c8831e81fb1abc59b83b50aa203f40ec403b82ce00ea0eccb370e6a0df429d80fb03b109be361855a80e309bc03883ae8d872c243614c1d9bd2209a570c73d0ab5118e7bf84629117054c357487390aa2f123d9c299168118060108023003a1654300415582a60a3c121815518b11d462ca8b4716761ecc4de8354801f2d1429c800e800f22ac59b8a67000d199644588730ea10c5e5a3834715c1001e59a89790c5e199418b8006981f213c4184c0d962a23825fdc2db17f50c8620c832098131a2437847118e222fda603c61509be1b82602c8ab192d2e863718ba090a320cc42841ff80b208140ff4bff808608140ec4bf790722fda392cb4105421c925adcb5b16712ff659c8061167206345adc53903490a4e59d87bb156109e613c829293572d04134853916b626aa5f5c8ab17d52fee45a8c9697f316bc29f85f6969f05cc4c84af594961b8c0d247a58e9a1e924c8c8ab14be1c0a42ccaf510b229fc4c84999969e2d1a291c5231ddd0c4e20c8312930326044cc4bf78d0619225f9c347179913f627e8b4696df299c5b74beb92f21c6c602896097cf0aac449489f8b2a) (q (ReplayFast.packedGroup 6 0x2e2428c8a690b7e23740a88a530f82241c4de8de90f5202b47e081c11d9a1ffc0ca40f9813239cc6b8876101ba18bc42381d1098a16a46ae885319d21f7c40d876909c6181403b864f0caa17044bc844b1156165c0318215152e1d145a281470dc630142b28f551f2620e401881fd02ca3da431982e71d8a0afc33b8293051a3b646f4882714ee0b5427580f90d061b7c33d86dd189a334c4f68b050d4233fc10c88b10d6639f45348a7915021a8c7728ab11b563bec24a86450f522dd460782630d763ddc7c58c991f82090454d81bf10061a2c5a040f99db20b9c7628e731ae21d8442381d1098a16a46ae885319d21f7c40d876909c637a44138a7705aa13ac1db83890ada3e4c03182150e8a3da45a281fd0dc620e411c8dbf112e39f453c8a811dca2d0474585290a7e3a4c07c851914d211c40a988dd14a63dfc12189bd19a636ac7e0836903761d6207cc85319d20e242b68f691aba3b142d4804f03b603e425c8a9905022c0c6d5847505821acc6698a1d0fb23dfc54e8ecd1f820fca0ccc8dd0fb1065677383f2816b013c0ed84b9016a1d7c0ca819903d108e61cf82391966026c3af864885031ebc122815282c7018c37a8597029a26d20adc09101f619a43f1864908621bd42f9875480630ee40188380828f2a5c10a883900c60a2c0fb814880af2d04564805705862e3a018c091042a018c3878031010a192437a814682931544102821500c60afc6018595179a1594324853b0dea0524018814681330374302806301320ba404c81630402081406e86051072056c2cf8281042a018c42980fd0b1e14fc5a042e9907215444aa859f180625643f382e903af14ec49e41639072037404c855103ae25542cf80631722181428d82bf180625643f1816f0f2e058c174853b01961c82174c59b0b3e0854429820d181619845a241d78132080410280dd0c0a20e40ad859f03ae0a0629d8c63019602445a441d78b2608540318203040e214c07e858f1226157c21383ab17d5056e04c8551042a018c1c08385050214ec018808510a6051e4838b4081fb02840a38415025d026606e8077042a018c225817f0e8a0a2c0fe80990896037410a80630e8a0a2c5a286e3137a03b204ccb450dc630145a386e3168a05fc31988390a360a1c2ca8a910aca0e1439a8091076e18bc02780fd187203b422e8b050c6a02cc1bc83cf01320ba426c815b0cba19220bfc76313b103b645b899e81bb20e406e849313b2180c0d9897901da2d1c0bf866b042a20e40318745168a112c3c289bd115604241558aef127e0f844b38add0fba1d9c37841d3968e047c49a88ff132503b641c80dd092603b4455883901ba25e40bf821500c627640d9874505161b8c2ca837d051a145c461860b14761aca076c0ed071a16520b1c04703ad03b62ca821500c627640d981fd0b161dfc301817f01da018c10a8745168a0a2c3718c0481db19ac41c851b050e2a443be809101da03ec21486ef12da181c37a865d0c9e194412f872f029a12e414781d302c612322c5c83901ba112c249c55111b20e0a225c21500c60e5e15c8b40871b15440bf866b10720e041c2875301220a0421486ef0a7625b430386f50cba0524397873313b2195c301864e81db2ffc076417f842a20e4031817f01ba0e3441c80dd02fe0a4a1c6cb4711ea2d0454782bf072e22ac26482170e722d1437e87ed10410ae60d882b8852725e410a80630b2a0afc1be838d07320e5c2a8827f11561ce44ec81b30c061e140fe8c1b025a0e841f5815d0b1505fe10a883900c627640d98603052603740bf8b4716561e141558629057e15443a28b4518ea112a0bfc83902fe0a4c59589d9107203740d9821500c61d141458b450dc630142ca844a81bb25e410a8063012225f437880dd01d61bd4593444b9eaa3b641738ec50efe2ef47398de9108e35c40e88dab0cbe209c53b82d509d637546da84930e7639f453c8a811dca3bec3228063107208543a28f69168a22ac3c28f9312f2180c15f837d07720a3428b88c30c1629a42258683189a2dd45a08e8b084208747498657143a265460782630d763ddc7c58c991f820aac4b3870710561cdc35245f38a8a193a225c44b0be625f2595c839165605fe2a888d902fd2cae4ec81b3042a018c15c8b4085272764301821500c61e141498c4100c608544ec8603052620e45958091152131065a382ab0c5130f60c0808a8cc311e4213841517d90a4e3bf81b31072146c143817f0aa21d1461d8b4518722d1c4de8661052530e61438a910122112c0b7848d0a5e058c1474661968e1984155893091b325e41428b7f180610a2149c44b0526024446c417f90721df40bf859f0fcd30b60ba87aa982321544278ad098130b6c3bd44f788ba1d8c27b8a4a80cf1a3c0334bf79ed6125c3fbcee50fed29ee2d585a116a11d6676683f38fd60fcc77e82630c8a1d6225ecefd1dee06a413184bc89db117421d84ec90f737a459c8b370b52211c40d849314f51df61c286af06fe2cd40488985107210a224ece7306ee127443d877c8a572d1421e830480bb2d04295805c97df1e1452640e1907203820becb41063205f203cc20500b201e25c3cb4105b62e1a5d9c83918110eb604a86c1112213921d3c3a717660eb25f2cb370a16278c5e6448188361202388c71116692efe42a87aa8953) (ReplayFast.packedGroup 6 0x1bdc06540d7812a078c05d88750d4a1bdc2ca87370d962d5412880d7159a239453482b50115039e5a384d318ee28644598b4510ce247422e8aa5053a1d12065c6b516a902d65a0882116b502664b9896711ce23ac487409780f6000c4b9859700c6085402d8a971072025c5528b86812f142c22285d912e6165c3f6896702ce02e45278b4080f7000c02d86fb0ce5016e30189d8809b0d2c4b3403382e210da018c6070c0a2eca004c047009a1efa001c00306960d0c38d4003907200c44c2800307f202641ed83d707aa016c031803313d62d144298008806700c400183f9130a0fdc1ed83ef07aa016c031807b1072026403188530066025c5a2407b90a60f54101820707ee0fbc5a3891307b60f5c10a868f180214ea004c2150d1e2f6c59381750a76032c57d8008806708543478bdb164e05d429d80cb15e200265948057015d000e4558f0300b608041028031130a16a410a883900c603d405a8b47000611944498a0105861c1c4f380e50d860264004853705861c1c41585510406081c10a80630b2a102c32b89950dee1a9432480e70122244c1bf8033054d00265a28b6f1ed23b147398dbf1ae21d841c48b5f0e0e33a45b18d790c86074450384e31aba1f7c40d8dc7044229dc16a884f19a63b644158f931f822c6c745840b18da195432b8653132a1bdc3528cff01c201ec0048737185221e446b85550d5a39f406b8e9314be32ea02bc74f0dd9000e02d8031130a085403189610e0e000c15d80fd0a7605345a0400380c600c44c2896114021c1c41c821501ca026400185e901c203ea001c03100c608544c2805b016a2d1c50089610e0e039410282c30402051c2a586c3168a20e404c88930aa2047c5a0840b0c1e14c432a816500ae194c29d88790066000c3588b8b148627620a6c2c300c6068a0a4cb450d0e1fd43f88873144210d20a3c2c30aa2080c103891300660ebc29d87b2823f1c1c41c837f0efa024403b864901f7193c32b89950ded03e65878c2b08d503d602d8203040e08041028031130a08540318401080e03d405ac031130a02d207acb471226214c500859700662c4a05ac95f127223f448740978402081463f8b9880b700c44c282151072018c225817f11560a2c3a281fd0dc62d140b28783012e0f541eb83f907b20f6c1fb809900b62d1410a8063137a292c30182ab12ce1c1c5ed817515e21acc401405b968e165402d8b47042a018c5ed8c8518de1bd42268b09023e1ba202dc853185a1fb45938c19168214a429f805b08ba2aac0cd8c8702ba022c0a889810825016e42a8b47168a20e45778a530d66298c400872b10ce1ba422b863300b61b5a04bcd710ec2112c031821502fe1d145a28b6f108e0744262828b0dc630147aa8d5d11563e4c018898505ce3b142d488391e06119450080970e0e3b645a38fc119d21f7c40d876901ca334c04c80b50a6e03d42e184650e0e0b0c5008b450dc6085441c8063073e16d44da89e701561aac21281630296176c30180e102a617944f68529055a02ec15440f59b7e0e246e3822104563a2c51880f908160b54739865709d631b44ca8a9f0dee33fc286855501f618da05ac839130a018c10a84650e0e039404c8cd31ae21d145a28b6f108e07442d48d5d19d21f7c40d876905161b8c45580971f82280476c882b05863c0c3b084c5180a3d547b481fd1f260b9c76280f51ae2211c0e885a91aba33a43ef881b0ed22d1c2ca8fc11f263b1410a8063073e2f6c2da89e719661bac6d5848f138602f40b182c1044a30742ad8ca51bd22ef452986e90dda374c50d875d117e1b3416a8e7f016903d66df8389109e371c110822b1d1628c416a80f91ce631b42058657132a1bdc3528cff0dda01ec0048c290d9a235c07a411f8c66104a07dcde9114503d62aa831481cb039407a40f99eaa3b646b8884703a235743838ce90fbe206c3b48dc704421d84262822b14620b542758a9f1d1626142048cd3013236ac20588190cae15544ca889b0dee18dc67f87c081bb2d145778a53085a2844531876c816b29e424e40998c0e27e204bc9bd12be292c3c186030555013e36283ac8063018c06e80770c0a013c01880970aa2167c10a88390b3a166c6018853041a302c5a48b450cc22ada04bc59f168e2a5c10a828b0e8a1b8c5a28a4511fa23fc4f68396806320e401880970a76159204bc04f168e2a5c06e862f0c0a18cc03b821500c60a2c3a286e3168a025c10a8a970e8a0a2c37181fd02ca2d145a38a971072142c35180990cf625fc46a8405055502665a28a990fe61acc29288d4812f22ac51e87830555024e5a389a9023d013e41c804f04020522027c59500c6085454b87451ed22d140fe81470dc635c43b080dd013218bc42381d1098a35744bc8e730c0a18cc03b82e71d8a16a441c803108963e4c60288ab1eaa1e0c2b2856d0712214c4278ce90c9e165c3ef86511036136c12f876909c603e404880fb02b608e46d58cd30c9236fc26688190442155453b8e7d05aa29e45408b6716823a2c294853f016a013c28c8a6908e222c45298f7f044e26f405986c51bd23f040498ed90eba025c77287a9049a3b3412483f30b9a0662027cb45009e2a6404d881110261acc0a6872f137a01ec56b40b59b7e334c6d580910b2e33a47c98f69168a35747398ec50b5208541c283b7016a))) (q (ReplayFast.packedGroup 6 0x21b45a28b410a723b1466a84af14e62cd40af8ce90c4629d42628e730466138c60e8a7705aa12fc519818d02da0ccc1a781a308910cce7398cd5166a12bc0af8ce90c4629d41c48233183a3b142d48d7103e62d140ec8dbf1036371c1998adb1cfa12fc0a38fc114e613142718a7705aa17847818379036237a44eb8f93106e357445187a91d9a3b9c4818b6b06cd0de64558a0112f63c0c5a284bf028e3f0443685391466061c19f83c906f22d142d8852a86f32d1443687450a7228cc0c681d9068a22ac52f8b3500d614ec03f80c7011e116c59881cf149e3e4c52689b319aa2cd4257815f19d2188c2d48d7103e6206c6df8ec514e629d42628e73071208cc2718c1d14ee0b542f084bf1bd20aa444b8d5d1cfa2b6c4518b670f523b34773890306cf1d6c5e783579b560da20b6ccd5166a12bc0af8ce90c4616a46b881f310362d145a08539146606340c381d9068e02d4781816c86932d045a288c9001e0f0a199c555129d0a8e0318033036612fc5a28b410246051c5a28316824714e429e8b350bc622a421188950d86026401f821502461534085416d9ae20e2459a85e119d239cc7628b4519aa3b642f185b105ce22542758b27120237a44eb82a3112e20dc1dc8e7d15b635740b68ee51f262f0477d8fc118521d6c3ae87a9181d0cb657385f6862b00cc15c8a5f12de22ac4f28ba900ee0b043de863b0c7e151421042c19156297c4f2807712de2ea432786510c7a18ec492411780e6045a15cca931689049e41d8a5d094900ee4d380630f5a1854429893b0ac6137c603854d0582049c42d86030e3206fc15c8773090a00ea160c7ad10a615342b1893b0c2a2d04023885b02e602ec1f6877485732d04161894b183d0a5e36485908443033c2ab41e98c061e0204fc95d17de1b02019c09f11061a045a280331682269c52f806312de2dbc4558c0513222fbc301816705721084328863d0c762ad414b832d17ba0b1c3bb409f8d022d14019809f16de2cda04fc5a91d8a1a045a280331d162d044d38a5f1f263da466a84af166a2dbc4558d5d108e26445f78d7114ea180c0d9835310361da40f480330d022d144c881b30c06301453f89a711562bbc52f8bef1682150459a80630482089c36087b90bfa027c05981b50581027e18a8a01169a25dc4b582c310ba165419289db05e2095c1008bf90d6a02b404f836d01360244564833283d33b6417381e9068e2d145a08b3511ca1be41a441e99e060d5c6748a470fb617841108dbf1bd2221451886f91146225c16a8fc11016226c54684eb181e3b945438903155a07a21abc7ad0df2214c2ca84fd0a9a11a42378b7311761a321a4cc710b2a1c542378aae86670f2c1bd432595f61a745e285f6862b02cc160c8e50e290ae6441896f057100ce0198681168a20941a386168573182c3028a5f052f22ac466404d84be1d2c10a8209057100ce14b8c3f0d022d1402680330c12181418a8a7105810c565a08b35062a00cc302860b017a06c41a38b41166a238452f88ab118a0c864bd8be4809b2cdc41b874d0ae2172c2228909009a13f20ebc0ad0bed00ce34081d7068e2d14019861683af2d0459a81d7062b117c230831483af0d1c5a087ad0d022d1459a80631212075c48481b1168223841a387ad0d022d1459a885309fa1e84578854d151232f445d84df179a21f4155897b00ee233a0ebc4230b9e185c1f889210f422bc405c82ab0c0615cc10a82b90d6a02b405081d70bed0c562e7892085db1eb434b8811122d0ab66df881905590ba6138853a8597180c41842c1906e1dfc3d242bb8d3a1afc3ea85f68563206c156cd7106cd0aa662a8910854f0b6c224411594a60454465429382ce323a0ccc98f03310a067aa8ec519fe33f453782c10e46161c40b41998dfe2b82033cb41083a095c0cc806684bf2bec5ce424d800a1c42124cec515b63b941654241934e264430183ac84731eec5a342278f761c7a110c3890441089600187aa83d3099455d40fd8f6e1e145eb40038f5a000a028c3a1081e022a021c5950a360a1c1fa8a9501fa0b1c02882691082010c17f41d1856202a20ddc8110d2e20020d1c41d176a0344039812c833725e40ca4199881e15e20cac8ab1835039e50e880b0b0a039a0bfcb4105b60cca0b1c14d0e89019e371864704e20bb40c2806682b715fc1a4404180820afa0a8cac1043d053629d83a1132d051e56185dc825f16ac20f8b80823f0b0c20e86c681fb0a1c2ca873481f7226c54640eb94be2d0464b86e3023607dc04d87b306420c6206fc0e501e603bc07580df070103d67458e7f10161c3474987310fed021620d801f01420214097405b8686159420d833f03ee016c04d40858032021461a40e79642228a06bc60d0d65032e2268356816b106c3f680b5002a215a03dcb4100f62d1204cc745040a1b0a04bc2db0e8501ee4f5800f1769016e4318324809b0aac3d040039072000c59b87c880672b0c3bc87a080630e2c1ca812c800722ac001897300c6016c018834b009a0d1c4af82c307c605d442f8aea8063214c54b800312e6085441c80630b2e039c00189730b2e018c10a807b0fda025c018868900b6193c32b8995152e20e404c882b12a22a945a080330f0a275a019c0b5168a2dbc0658b410012146c16982c70ffa00cc13e40cb81ae08543d8867f015a) (q (ReplayFast.packedGroup 6 0x9945ba8199087a16c4585834718ae2c0c50e8145150e093c7bb823b04c214740edc7d3134906665a282b71f263efc0cc8b008393117409b8be9127615340598599011612d43164155968a0d3459a88e508320a9429c800f087a04842d88b0b0fd227040458b2d175e12c403981550bae1a0209bc9c9026d00960308419019204d41a18b3711ca2d1415285390dfa14cc0c3818d176a295c5c6821f004a1e5423a8799053a11c40f581da80ab2b145a282a50a722cdc3dd88e912320f045ec8055094607bc10f41758a9a0854576414f91e2053a02ac0c9083625145628b450f762f641e08175060a01540e441ef81921eec45d8aed048e1d920e4c1ef17d2026a0c2c833160d03a66518bf680f30fe41a18b370b7203a41238079052e06141008c3a81d30d0c1fc85b911760a5c45581c880f32d94122824308320d0c4ef853f0a52054c617875701d20c1c03c41c9966e061410089e3039207e214bc9b7013509be3dd885084832624536406d95720d2c4ab89bd14961b8c3818a6915e22cdc3dd8717146a01b456c81128467228c31b41138836032409a853b0fda1ad4593861f112a044c42b817704fe121a118c8fd11fe05cc46d422d8d0e17da0f6c9b118f61eec0918b408047008c0108b0283d317d42fc8c3683a7006400d8b0283931b8c6494175968a03243dd8ac507822f64182817510ae2f1c3cc81ed03d624da0bac41b0192029c3f6848103da2fa206dcb37166a03241fe8a2b008e250426b83fe81272d1421e8b0b17e5018e33b80d900bb036c2b64033968200cc5a38ac30f76018c4998093168a108c29c82a500ba2d0401981991669017659b88370e9a27ac45a85cb1376074c1f882df10ce2ebc053817500b906664998b4701262d14152842315861eec31489b111fa23fc2de8173175e2f0405385df078605d60c6845282db2d1c3dd899881272d1c57880928103269473f406f962208a2026ce730f520ddc398403b84be05d4594403380762cdc41b8033097e1f2201dcb4100de14c40d8803300762e5c0b684bf00c624ac178804d040227fc38f83470b1101de5f6858f0a76023c1e9838080df297c019803b172e2d040b689a7166a018c4558c0503d215044c88bef13b606cc1788201009a01bc4728b0908320a7c5cd406f934e150402681b305e208044ed8b970fb623b44ff404d845a08c4519403b968201bc586803b006601340b68b351682137c52f88ab00de01dc06a88ab10a6269c25f870b0e02258457b8b8512d62f1452a804480ef279403b8b0d0e9101be01d8e73006601342b1855b1cfa3354257838902da211c18a8a7914e636fc5af8a75046608ac53b870d1276269c5a085411156214c52f84df097e30140f48aef1d1629fc37c8e9300de269c4558aef14be07a442984df024e0664149406f9d8a2b6c0378b3507f20d3c25f854d00c6032463481210b2a2f344f181f708fa145425b406f90a61a544768ed905ce3b945b38efb00de28747508585164a30dc3058cbd01822b1c433808081ab25dc2804081815a27fa026c08116822cd44938cd5095e00cc2d48b3502be190c01d8e73058205b46b888ab168202042ef853103621784674830b097e018c78181c90e3e2bec256804d05da30dc50084af07120c547458c6d1d8a22245398dbf16be29d4119822b14ee0b5425f82e708460fc45b3826f1b5637a41548e7d1aba3a4c3ec80d5046a12a45e7826103523b9c4818263049e09945bb8132839333542578033071216a459a815f0c860c545398dbf16be29d4119822b007639cc53b82c11d8a0b540b68d71168202042ef853103621784674830b097e018c76c82e7084613ac74583f104de36ac6f48adb055a3b943ae8efb10162ab46078265150e093c5bb81c9068e137c031856f0df20eac301886d067e07dc58941c98266098428e87d91aba248a099cf5f1ef23f042908316810333542578033071216a459a815f0c860c5401d8e7302da3a2c6368f9314e636fc5af8a75046608ac53b85e119d2297c26f8b41134e12fc03182c1115630145b781e90a823b145778d7114fe35742ad86f905aa2a34029880b1d9a3b9c4818b6b00de37a46d587d9179e098c132808115f6090405982bb17e205744f040819f823b1476c831705ce2b92037cf9300c63c0c556826506663f046078a87062e0e42029cdab0f8100ee0198053166a00ec2b184bf10a6153449d8065868e1024023851b152a22ec25c403b82da2cd401d405396822cd402982c70f89014e0198b35168200bc023816d09be018c17585110362303447082c90a62020403f806f0ac215a402980b30dc201fc0398081134e12fc03288df052e257c43687ee80cb02cc09983a90d7a072451381bf18f2085438c820106cd014e0298409020e0df4177806506350bae59a82eb19aa12bc01983890b52057c321831514623a2c7818b410bc233a40b684df1b7e269c25f80631f260de40b68b4e86f33b1416a8dab14be22ac6028aef0a822dbc0f48d7114fe35742ad86f90f82226c5468fc110163b34773890316d62ab4132837906672bec12086c106650de66078a9312850d9e349882e86671a744ae895f0bee261c5e5432d9d42235c367832c862b29d41198c1c80f72d045a288c900f50a8e5618a2d151505b6019816d097e216c151416d85460ae418a803300c6) (ReplayFast.packedGroup 6 0x1d7473f880b1d261cc47728b69120635c43ec8b9304c6099455d8a871e0603241ad81350a76027459b899115a606cc06d409d9eaa1aec7bb850319323e2c2c3802f8656079a014cb4513d622d45a0842300c214e41528319002e2d1c59b8b35005e01ec78185b1001e3dac7458d5d0cde33a40928a7514b637a441385a9047a206c44b889b0bc233545358a311b7e3f047c98ed90dfa0adc0c38029035e07ac13b8d7108f2228c04e80f502223d52014cb451682005c5a385b10dfa061c15b85390332108c03082a5063201ec78189eb166e2cd4017800f1ed63a2c6ae866f19d2049453a8a5b1bd2209c2d4823d1036225c44d85e119aa29ac5188dbf1f823e4c76c8113116a108c52f847308ee21c44a4830300520d7c0b541139eaa03d46b888a28223297c4384085810a0f6c4cb402f968a23242d882a50a72003c2118061052200bc191845b04ee2c2c186410996ea287464c81450f8503c66ae8d710fbe21ea074c9d90f0a0bda034c9130f45009642b8b6c802f009459b87bb0efe27640128b37106e005c1ae40258f7601a441c861d004a01a44ea402581d2005c12b802505f103a60128b41002e006c07480790c4103a600b8b41003600941b58b45137a01a412b820500b207f40c587870f0a0aac4558aef147a22ac08489bd0f76242c0888a6504362b7a03cc9df0dc62942012c0690f76276401280699682005c0348b350f76216c3ed4069966a01a407487870f0a1dfc0d989bd07f20d0c5a080170fb61eec15588ab0222207c577831314ca032c2698a450b3e256c5ef80790b7220cc5b887650c61032e47280cb0c962c2411040e99682005c53040698f0e1e145a08017166a1f6c3dd82ab115609045a6895f131e25dc53089bd15de2acc56f405b943a0512008cb3515da004202ac17312e9005e00b87d08087018429c81fb013100c602d828a804f1ca42f740179682005c36c806100aa10643dd8069137a2ae4578878d10722cdc54b82cf13b22c7c4a6821510aa1e143c387ed0df20aac49886a70e2e032c55f88ab12f22bbc4b38adf0e6e010c08985a30b5a159c2b5856f029e1b8c5298a6901d205942f8842d01e206fc1d38215077200c41ca8bd107d20e1c01389a2829f016c4a94113952e018420c878d0756044c0df82990a76254c5d08c3a822725e4167821500c210641d78c210aa227dc056895302ca27343718a0b100611ac35486b30c56145a078c5f1015a02844018bd1017a1aca074c06118762d642608bb51131016e260805a80870b340214069802e2d04034805480db15441678425042a06cc18e406988322d1459b87bb152e01a44e4834d00c220e43dd82cf08d60e4c4e683a1185901a659b8b4506862c7a02ac0170f762764012c7850f0e2f9a00bc025137a1eec4558aef002e044442d882d129a1e143c3883b05562b7c5324017804a2cd45a0801700c201a45a08061004a2cd459b8ab901e222ac4de87bb15e21e3438b8a35002e01b45a080251572005c0658b35019201843dd89bd15e21e3459b83f90e2e28d45bf88e5083206cc26e86a700aa1b8c5298a691092135c0b8891a80db294439688db0dc6044a034ca3d09ba01b202ac61f03f208540b282cf0fae201a00bcd5d0cde33541148a7514b637a44138a6b1e06009455c82e71d8a26f459a8b370b522d041c48dbf1f263b644558d7115de0d4c40d889714360b5427580e919d2178404088a315523b9477d8aad04ca053c01289bd11562bbc0748de9004a2ae41738ed91d8a35743378cd5045229d452d882714d62cdc2d489bd166a2d046b883531036225c50d82d509d63a2c44d8a8d1dca3bec7818aad04ca0adc15285390f762bc43c68717146a36fc67480611526108c2f0873f1ce6228c4058145150e093c5bb806904c214743e981d30b0a07a407f8687036617dc4c88055002d01a60308f931ebe273c7bc8fbf00d2048c0d98990829f3da4745880b028a2a1c1278f770a060a54130851d026f36ac3ec40f189be1be43c3899081d326f43dd811110b620b44a682410f0a1e1c41d82ab15bd0156056849907490096012885301d22cd402a83f906862cdc5a088e5168a14e43dd834d0b7207243dd8b41004a2cd459b80e90686055420c8b45054a2cdc42d882d0f0a1e1c0d98247055622ec2bb80f1051e061c37e402580aa0b9c76c8d5d0cde33541148de914d629d452d882714623b1416a84eb01d23a2c5a28b35166e16a45a0823d00f627ac549881b1ce6225c6368e7d151a3a4c7728efb1f7e03240308419168a2cdc7c98ed9056e009443385b70b4e1e747aa864505661aec131814507ce287442e83370a3e05ea02ac0e90f762b1402a814f026e01ec32c88ef03db05cc42d405581d22cd45a080610832032409a807b00a906665a2843d0fd103a67458d5d0cde33541148a7514b637a44138b45152639cc6368b41084601845358a311e0614e459a8b370b521eec7c98ed9056e066442d882d0f0a1e1c0d98d710a7a091c419883b02f20904155835311763b140f68b4d10361b0c16a8f55131e225c7df892d1cfa0f1c0744199968a0adc7458d5d0cde33541148a7514b637a44138a931ce631b45a082a50a72108c59a85e114d628c47818f6b166e16a41c48dbf1f263b64674823d0562225c73e870d1d2605e476282e7151a13ac7728efb155a)))) (q (q (ReplayFast.packedGroup 6 0x18459b801713f5001659b800510a61eb42a78b41002e2d1c0048b450b6210f4560852b0a72066415283470b2a210c5048b3502aa091c45d8599193e0a3c161868480b711b42338ae8809b3b6417384ea8087285439840298042007c00c8b3501922d2a012c5c90b461e8a004c00510861eb4504885b10761e143c38b37166a001442987ad0a9a24ec5a08061002e2d1c00483470b2a28d4014853b0b3200942b68129018e031406c8a05173d009659b8b3500ca0d1c2ca8a351156009408e812b0216012412a825b068e165451a8423166e14ec2cc817716e6077428a8519096e054c3d1828d0b46244c463833b182e10e2014c70f0772030c40a8b8507f21c1434240259156108c0308b37027214ec2cc856d051605dc502819f00721b8c0ee8c0514a61174582848b1785002645588530c2a059c1498b0514ca263c3828aef10c900160028017168e00241a38b371682146c13d890500120b9c76c8e8b1aba19bc674812514ea296c6f48827166e16a43d68d710fbe206c44b889b16823b145468ee51df6001400b8b4715263da45a28a6b14620b5427583891b7e3f047c989d9152e1eac10a83091e062ab41328abb150e26ba002c00905ce3b647628e731aba19bc674812514ea296c6f48827166e16a4002823d1036225c56d8ee51df63a2c73e8e9314d628c416a84eb002e2d1c1a38b4108463f047c98043000a2cd40048017168e0b9c76c8ec51ce635743378ce9024a29d452d8de9104e2cdc2d4823d1036225c56d8ee51df6178466a8e8b18da29ac51882d509d62d0403087ad071236fc7e08f931ae2228c405814504c609940128991036600a47818a8715763da40914025901635c459a82e71d16108c0308b371f822d1c76c86371e0603244728121022604d40128f6880872d1403d82a50b6227ac21e84f51e062f4c02d875a8063074c07f40299ae22cd42f08cd505ce3b14211806119d22cdc2d48d5d1db203244728121026a00946d58f69038221fc55d4005802e2d1c5a087ad166e20e40348017168e00242ca82e71db23b147398d5d0cde33a40928a7514b637a44138b370b521eb46b887df1036225c56d8ee51df63a2c73e8e93107229ac51882d509d60d1c5a0842300c236fc7e08f9313b22a5c3d588ab042a21540218f69000a108c0308b37146a037c0728b7f110e31442dc80631876031c071859904fe30f2002ccd3000a269c06a854115de0a2c0fb82090e96039c497814504c6099455d8a8703523c0c28e855f00621f4c07b804c800b0b9c76c8ec51ce635743378ce9024a29d452d8827166e16a43ef881b112e2b6c7728efb14d628c416a84eb1eaa19147458e7d1d2631b46df8b41002e3f047c98cd300da2d0403080851682005c66982e71db23b147398d5d0cde33a40928a7514b6209c59b85a90fbe206c44b8adb1dca3bec5358a3105aa13ac3228e8b1cfa3a4c1c48dbf1f823e4c01485fb000a039c590811080db3c0c140823280d30d1c5a285390b6202dc036404d8fca228a014ced9189a087408440098f5a00a40268e8b1aba19bc674812514ea296c6f48827166e16a46b887df1036225c44d8689107229ac5188b41084601841c48dbf002e3f045a38f931db21c9c4ec8a970f5625cc3c3821510aa059c0048e7307f622ac14987771cfa0d1c55280b51d261c347b48069042a2d0403084230eee1fb4455878712e62cdc00b8b47141a03240908251015a3144576885f104603cc09f80ef02822c145e488750ada06fc07585950402081c29d891300e2327c05440698f7e251c30685470ece01a47aa809d1d420f1c10e88b918220a2204eca1d092e3b945b489030c8a2dd464c8f8b1eee1aec1318b9303b501a644180ea80131c9c3d689d90f0e059c3d5821512e62cdc54b883908460184515800905a61fb41ad827d02e22814297809b154a3232004c689166e20e400486b8809b005c5a38b4500f627ac45a80e880532cd45a080610846036c0648135166e005c5a3812111ca35743378ce9024a37a45358a7514b6209c5188e8b0b5208f440d8897113602747398e7d0e1a00a42f08cd5071236fc7c98ed91ae2228c405804d1dca2da4481814f166e16a46ae8ce9024a08f440d88971b7e2cd42f08cd51ae2228c4058ed91d1619bc53a8a5b104e226c7398e7d009a3b944818a6b14621c345b4896f11562d040308423019204d43d68389002e3f045a38f931322269c52f88830a82049c5d881b310e20454075855f042a09545c280ad144e04f40a084f901ea3da40348dbf19aa0e2409b40699726098c1328abb035236ac03481e0829f3d5432280251ed2044e7aa8b3500c2108c0648135166e178466a8ce90b5235747e082e7022336ac76c81c11726098c55d86bb03523ddc0f0850303a61382012c359084614e42d888c9182a00542af8361077a0092034c51f00d103d629e87c681b735743378ce9024a37a45358a7514b6209c5188e8b166e16a411e881b112e226c04e8e731cfa1c340148b350bc233545a083891b7e005c7e08f931db23c0c6b888a3101601347728b6912062ab41328b4f1eaa1aec3848f5d150e2e4c09b409d80523a2c6ae866f19d2049453a8a5b1bd2209c59b85a9047a206c44b889b166a178466a8a6b14622d0421180610f5a0e246df80171f823e4c76c838f152627447b48dab1032) (q (ReplayFast.packedGroup 6 0x23842ea85d100c9029e7628b450c4a3dac29881b11d1617841c48dbf1ae216a405381d3023608143e9821516da2f3c0b28a871012093c4078f770b76140c30c80d784c2031e6d58234814f2d14312800f08460d1c2d883c3054a0a3c05383b081872d14030800f084600441e18887014e25a205bc5ab04b614d205ac409050e0bfc1348641011e2f8a055c06f10b5028e47981ec813b07e41458165042a308a029c0bb0e8d00c62f08ce900a5008e01180308133061c5194085931a1a6c370889e80df26343c28a490f0e1b044ae40519b7e0e24414404d9072131c00182ca806b1e1c3c2800505461eec2ff800b006a1804550404585ae0b740284037800a0b1c5be86c5006b14e403088390f56275c4f08215036605cc0c6874501760532013c1d91689009641c8787098e000c111400d966a18ac01340078efe001a002c00d000a29845a0400d801a00943e840178fb62d02002c025000a1f42008c8670b6231da002c017166e001401a8011036210ec5ae8b40802f0014012801700de00dc0bc8044806f00dc7df808505ce3b646f48b370b5235746748125004a01bc051881b112e19bc53a8769104e39cc7628adb1dca3bec1c48dbf14e62d7c4408a1b1cfa1b94386804d1e062ab413280170bc200d40068f6b1156026466a8d7111461ea40a28a87049e3ddc281818f04c214741ab4099907225e407c4037801a00da042c06f004a05e2037c00511f20042022c7bb013100d6002801109f627aa006c0250022001459b800d0f762bc404289bd0f1a005c38b8a350cda00d405b8005002e00940088b37001a1eec57889bd0f1a217404e4035836214b417083f905c62dfc0378b6c801b00943dd800d10a6001400b8085008a0792006c085000a00940068017166e06c454480ab07d600d451e823115d902ae0028025001a021457887bb137a1e3405b408595720092008c0ab004a1eec008885303ca00140228016802300943e88b4500220d1c1a58a3c802302ac59b8017000a06c45448b45002202ac01287bb002e001405a8b370a1606c42ca8a3509ae2a2402285730109004600880b7800a005c59b81b11512142c012820d008a167c51a84d70f76167c0f280858b8a0212008c017168a00943dd800501920fe4106804513b228f4118859f034e004205ac595146a2cdc0d88a89083603241fc871d02ea2f92055c02515722d1201ac3f9006a260a04ecb410b6214b404e89eb016e2f5429681b9031a082a012c025047d028e67487a6813b109c5c040718a1e212a012c071000a005c01287ad0133011442d407b8f5a27c2038c02500e225bc3384071800a1e22012c7ad00e2001400b807b008a2d1c222802509fa2cdc0d88a89068e142c2ca8a3509ae0d140f280859176166414780a10d0a0e1c0ce407b9682005c2118005166e0184298802500e206c45a384450a161ddc1a588eb11ce05cc46d81a50d6a029c527815d0c2d009603d8005002e2d1c0128b4080cb16541a38b3700ca10241438243179a222c1a081e6804b2cdc28581b1068e165451a84d70ba2175403085df084620f4443808b02e221245bf8207040614ec2018b510142009203dc071000a13ec278801713d21ddc47588e702e6236c3334071800a2d1c00b85d906b20a9c5a0406f831a127c2508533011500d62cf820c802f1eb459a801710721f2200bcb41166a005c59b806f0f7620e41678215000a06c45a2852d03f625e45fe803480df005c5a380378692001201ac42300c20a9429689eb06320f0c5c78b3f014e23441a58a24802f2d043268b350b8e001459b8b350e4e005c3dd89d90f0e30245f340179f822cd43938de9000a14c441c87ad1412275c3d58c3313c2059466984af1ae235e40378a75166e16a46ae835310361da44138a73098a08ac2118b35000a29241a381b1042a14c419f806103ee279c44b8a1b1b7e0f1436882030412081c51f8787148633a476c8b0d1e061bec762859501320a3c16a8f6909d6005c01a88a31cfe2aa47728efb155a00dc132830b0e962dd412c8f691d8a3c0c76c8e730f5224bc0a28a87049e3ddc29082610a3a3a2c3e94037800a14c40d881f7051e16545868f03088a142c1a38f55153e1aec7bb850300e2287c4ac8a95080218d42ea89c51226133c01b4071966a3b643d48979028a184c5438b1b042500d62118cfd14de043429d8299074d005e2118061042a2cd441c868f185a14ec14c82850aca0ebc1bf897b10ce024406b8800800b08fc0028034801326244b58960800b2d0400287db166e005c5a3800904a500d600b8b47068e00145a08505166a210c01a406d8bf6093201acb3500da22ac4bc80091e0633a46ae866f19a608a453a88391bd23b1459b85a91ae22ef407887df10361da44138a1b05aa00d40d989d6806b2cd40028b41002e2d1c00483470e820894263842300c226d402b8b370d5615441d983b71ed216d4055831104ae028c7e08f931db2280c56a8631017a00d40a585ef01c21b8c29f82e5138a2c1464b80ed1eaa39cc2b68549049101b659b8017168e0d1c0028a3880d30cd40ab4009802e2d1c1a38b41000a298400486150cb62c143d6885b02e602ec3c2816710862cd449d8017168e00142da8b3716821ddc5e4842311ca06fc5a181c7074a062c11b89f680132d0400287db166a20e44a382570846) (ReplayFast.packedGroup 6 0x2d1429c8595061e0d1c0078423054a039c0b58a0104fe25ec3578063073207ac48340e7827a2d1462c81310486091412d8a7b17c102865a281990b622c2c21182a51736028458b4031968a14e40cc8423128a2c5a013cb4100c22d1429c823f166e00445a3860107f20d341a781210192107405b80270046039c09e8b7b0262124410a87630f5600c2073c061168a14e43008595009e2bfc04d88670b4214540d58a83102a075c36940e58d762dda071ca7316bd038653984c481bf3f0459940db9f821dba06cc09106d9035e4e28b3880f324ac03c409d85e20272066c7ad030902e65df8b3c816f175c09740a3888a13b204cc365159d004e009873c810f01ac13340718ba201c203ac0fb168101ae114848280bb2cdc472803f13be0fe43b181ad0b8a21a202dc45d171a0d541a88aae809337a41c48dbf0eba36ac02440558f4e206a027cb450a720542024c8190f4d00ee57d803a808f0a1402d40318a72239403080a2805f074435b4023819204ec04786d3010630ba008c0230022001401784df0d8a1b82017c023010e00444d3800514be2fbc5268787009d008e5a08031032e021c0088023005e2394002816d1322229c3c381730e8e2d5c059864b06c6022a01bc0cd11ca0d3c1fc864b0b2a1b5c0678bb504f209fc06c873506fa14ec02e402f802e008e4558b41010e00444d380050062065c0308023083a03241fc84df15f6297c64b8a4d0dc606cc3c383e7075a09c434e806b0139008e0b6834f07f2137c3d689a70daa2fec57786e314fe264445380d50f0e05cc3608325130e2902008c011168a00dc5a04011806200445a28b410a720a945fa4011832e00c445a802314be0044441896f121900461eb80050046004401787850f0e21ac45a87ad1106297c569824b13ca19fc438896f02e611ec308861b0ff500be011800509ce22d4011801114be00bc02489e4805f2d04030803101922eac45a87ad0022297c5a28539032e008c43883d7005e1f1c46d809880672d1417e85390736061c253402f974e0412008c031019200440cb807b10a62a14002869f168201844c68031058e011c1fe8b450a7227f4081814300660f7c29e89aa8023008c00287ad00622d041638b45032e05b4064841d005e2df402a85d30bae01845a28539054a00444a2832301360c9c194818702f6130c2084055800a008c0b6867f11be00c41638b450a72065c4728627017206b41c986e117ea06fc34c805480472d145a08023006f021c01881970192210c00286c50f5a14e420e806103b230b401b804d0f3e25e44558a5f0d8a1eb45f786c1012a199457e887709ca18ac48a822c8047008c5a0800500c224ec0cb807b006205b45a2853911ca0d3c1fc80c9083a00a463480ff002a0a6c564817d00ea0abc0b08383031a13ca011c031000a05b45a0802308ba02dc5a2801500c214e40cb88e50146065c0188b41168a0054030841d0ec6215c46d87ec814714f405140b780c210740648b450a720d3c14d827115920c641f38075065e0cc415780b705f61abc2d0859302f5008e0cb8b41004e00c45a280151d1633542578a73032e16a40af864314ea13140438005168223943d681471f820e2401480610bc233a429c8ec51f2636fc52d82b91ce6297c45584e3149a1e2c6b881b31aba1434011853d090613a40288dc705aa31b42aa88891cfa3a4c50e8ecd1dce2dac05180d70fd636ac6f48368814700a41fc853b112a028c39e808a81af3a2c2f08ec50b5200741e484bd1b5637a411a40c7968a116415040b5906620ec29140a3835a06345b640878062001404385d902d9027e5a38af311c5021e018800516820b6c206893280ef0cb434b8c36806300c40cb8005018e065c0d8803104ae001404f8227168e021c5a0892b145e177c4b186d10746248458a826b04f2026c44a808f11561ce45008531036225bc4bd80a309fe17542e880b500ed031e5a081d9168a26443c2878711da1f6a05ac417063e068450b40a3839e072c080409f832e00c45a281d9168100c65a08197000a0184018809f000a028c053c8df0eed028e762800500622fac66a84af032e16a46b88d790c8629d452d87ad028e3f047c98e8b0bc22d041c48dbf1e0637a41ba882714620b544918d5d06a6206c44b80fb00ca33a4451880b1d9a3b9c4818b6b0eb62f3c09b409f9156297c3d680d5180a264445389a70dc629f453f878702e60c944c3809e80cb06d447b80a3036900c65a080610f5a00144998197036214c4018830b044e229c57d82ed00ca30dc4558beb140225bc66a84af0b5235c46bc864314ea296c76281b11d1617843d683891b7e3c0c0028de906ea02ac154882709d233a46ae82d51146086440580fb09523b9c4818b6b155a0b440538e730592011c28887af088a2a2428485d50ba202d2053cd5d1d8a3f040d88e8b0bc235c42d487d3179e2a1c1278b77014e3a2c03085e11ae218942dd833d0b5213ec06382610265029e7b48f77151214842dd80d680cb06c43a5825f0412010e10a86d0806300145f58cd5095e065c2d48d711af2190c53a8a5b1bd2209c74585e10f5a02ac67482b1112e226c1ba8a3103e6051c7e08b450c4a2d0449983891b7e3c0c040870d047e3574018880b0086030c6ae8cd5168a189422881b11d8a3b34773890316d62ab416880a71ce6))) (q (q (ReplayFast.packedGroup 6 0x16541a380350082010c01a8023000a08fc59b8b41001e00841a3801f07f200dc01380250e4e066a021c23f003e00140078021166e00d4011898d068e165402081af0c9616541fc873504fe2c24067808910ad01061dc8684806b004411f8b37000a003c010859500462d044558347005e007c01a820f036a23dc47981730e0629a40208023127501064f1859901362d941218245068a01644ba8029133a08542d785a501ad00d611f8b37000a003c0108b410196007a014c09b00b201a2011c01f002d00865a387bb0991007e11f8b37003e00145a08021001e1eb42648b0d0155008611f8b3700221eb400f800f000a144c010875109920d1c017802300520192011c01f1276003c00287ad099200443a8823f00822cdc5a088ab0a76026c03188f70d8a013c0324021800a01340cd401f804608fc59b8b410022142c45585df001e00d43d6800511ea31d451e89bd0bce2c343bd807100422afc55e80430bfa1ce416c80830032007c53e80c502d6016c0b8857d138e11540db8a230c71008e007803500221eb400288f518ea08fc59b8b41115628f44de85e715de2afc55e842301060d3c02e802f004614ea02ec23f166e003c5a0803500f6001447a8a3d08461eb42f38abd157e26f44558aef00c22bec064805d12f230b44b38073101a0a0a041c7ad000a25744a6828280f7001447a87ad0bce2af455f88ab137a2bbc0d98a851632215456f8283148100d611f8b41166e00445a380350a16177c03d80218b2a2cdc010802f056a09aa03dc23f168e2cdc5a08035161a22ac00287390f5a01c42ca8a0112f6010c00c801f018a0d1c02dc08f166e142c0d880610e6a0afc13f808307a60f34490817110922fb4215825b0d69010e59b81b11512166429d80430a9900d602d8b41006a2d1c2ca807b006a001411f8b3700222d044558a0100b62d1c2ca8061001e2bec3d681770402278c53487030f0a1e1c360895d0586018c34e80d9013a01cc40a834712f60df43e68471163a07c4457407b80f60074142868c80f72d1c1a3823f166e001444a88ab140225dc4b58061001e2bec3d6807b0f0a1e1c360895d0586024c4bd85b88127026c2cc853b017a091c2a689b9042a02b43a280730292223c343407b847e25ec5a385950f5a171445d85ec80c7278c53487030f0e2c14031407390022e140b2821513e5016e762823f1aba19bc674812514ea296c2f08b3700222d04002803517d6335403580511b7e0e24071822b1bd2225c50d82d5001e16a40248e7f15522d1c2ca81af035a09ac01788ab03661c0c52c8a6314d203347818f9300c22bec3d68f55150a280446d842510aa25ac45e80b50f1e2f143d48b671d9a2a7c3cd8aad01ca037c45080db165e3e2c5ca8f690a721f2c2fb8895015a241a01ac23f166e00445a088ab168e165403087ad001e001420e80c9069e008c0178035009a1b1454b8b0500c6016a01acb4700ba004411f8b37168e16541a7802f168222ac00781b3035a1c0c534803511b5018e59b89e314d2294c5f786e306e62c8c4cd405d80220d3c5a0841d004608fc59b8595005e14ec06480610f5a016c11f88ab001e278c5348703000a1e143c386c1047e2cdc0088b4111561654007804f02e62c141b98891051a10cc054405b912a166413a8130809f08fc59b89e30a2a05dc1a78121019223941fc859500c2003c0028afb0f5a02cc35f869d01b20d8c04e8c2f020e0df4045853f150611c40c08526806b2d1c1a780c9083a16540308b37141a04c409f8141112a05dc0c989c700e6134426583b50b0100be142802e801f08fc59b8005168a003c01a845d087610f45dd8441087e2d1c47a87bb07760f740278abf10ce06445a08539082222ac107821714ca0a6c2fe88e500c6017404d853b00b605dc2338849036613dc1378c270ed6274a01acb4102d200d2031c9c104e6009a01ac00f047e2d044558005006a23d42fe8b450a72013c0208092806b00140078b4110a6018449d823f166e01ec3d68011168a2d1c30085390f56019429e83f9069e166401a8026809f1eec57988530d3e30c45b088050fba1f5c42687871745010659b807b127622ea01ac3eb062d009e0478041020d003e5a28005001e117421e8b4711ea30c2007c23f166e00d41028b4100c22d1429c80270f76003c41c8062801f08fc59b8b41115600d45a28539004e1eec00288f5009e2eb40508035047e2d0402780c9000a22ac00740a1814208fc59b80270f7600140d9842501d1028645d82470eca046a027c23f166e2d0401a81e7168a14e40138c67048e108c09e820500c2001436989a1015a1d8c579809c806b08fc59b8b41004e1eec5a28005009e2fac01a89d8809f08fc59b8011168222ac5a28539004e1eec00288f5009e2eb421185fd01ce2d1429c80a081cf039c0b5818d13c203a657980e8809f22ac013800511ea013c2fe40e9800a2d04030823f166e2d1429c80270f7623d449a87d70fb6247c2fb40e784fe1c94579826d17061cd4180404f9682009c3dd800511ea2d1411f8b370022007c02788671706039c074401f803e2eda074c061168a14e429e83d081cf2ee45c481c3038a198c5988b17011a122c42b4063952e1a42013c7ad047e2d04002802717d622ac5a3800f16822d1429c80a1168d003e59b81e706720cd409e820500c2) (ReplayFast.packedGroup 6 0x425f8b35167a20e44ec82cf167206f410a801102fe034c03f83eb012e001a000cb3500022cf459d800b00072ce45a387bb1072000c5a38af30f7620e400b883502e61092001c9cb139217fc04a8173098e000c4184011968e085c002400180022d02007cb35166e21143178979001e1a243798b37023218bc53388ac80032cf459d8b3500022ce45f580048003000459d801116721f4459b8b0c8023234c000c0011679003e59a867b0dcd000659d800b00022ce2005c0051671000659d800f00422cec00787bb166a2fac3bf87850f0e2cdc51680010c960074022806104ae007c0e640019676003c00d80610efe2cdc00c87630f0e1e140098af30b2a1dfc59b87630f0e1e145168b3b0f762cd45f5883901a2034c3b285ff0172253423586d7189e002c05d84ab07422af42f5817116b206045a28165000222444468aef141e0a344ee842d09de28a424484d50dc628dc3098011015e02fc0ef40218f76227200fc77f166e1d8c1cf841d069e2cd441c80d101a60e8436b80bb04f205cc33d857b02b6192200ec7870f0a066c59a401380c22cd45f5841d145a1eec41c85ff0f5602e44a6846b189e002c10a84ab132e04c455e8013168a223457784ef0019004e03085950a72180421e803d0025006e3c38785145a1eec59a8839088e19d4036810f189e002c4bc8713015e21bc22140198f0e1e14151400f9672001c59a8beb167620e400c800f0c960894263801b00c2007459d801b001e00640308785166a2fac1a78971044a131c32587ad12f222ac36087ab0d8a25344b387f902e62c144c380bb112203741d08066803b00740338a51137e1e4a00ec42500a60e8200dcb3b00362cec59a8225098e1e140cd401b966a08942638839084a1edc0cd400f9676007400d8061166a2fac20e801916761e1c3c28b3517d60d3c4bc88ab0d821eac362821502e62c14446800d01a2034c1f5800e803b1eb444e401b967600643d68b350f6a144c3c3819a8033165459a8beb069e26b45a2401597d614e405b8061083a1d8c1a789e1059e063410a8745023600541d08997026204b407f829b04e22b240c18bb5057a0abc015858f06fd00363d681310076015c00680ae802f1f3c47d83e080270f4429d80ff030e1d8c2ba81f4800f2cd459b883f000d004653481cb184a294a004c0091679003e2ca850680130014004809f001e00245a08925166e0014008898d11be25942228b0d0ab2021403787b710b50046002800911be1ddc00880050042003c4928b370cf10046492800f166e142c0d889e3001200143d68aa71682003c0618008801f002400284e7001e001400480a6801f003c5a080c9083a2512007c00500122a9c00b80050012029c0078b41000a2bec004867f0f5a22ac1f281730e06298c52c8011130e262c5e288db16322834568892916a602b45098c1913de27d452540118012001446f8c8e801f065c002800911be2d141e0800f04ae06442d98b410a72031c0c488a5043e029442b81fe801f002400288df0eee2d145a085390012001433f87ad11be0f040cb812101920054472841d016e004412a800f085e004c00d801d007e079c09e833900521b4c2c684b314f6160c08b84a680272d04064803080232d1429c80b7083a01840908a0d026202b409e813f028200cc43385a114f617dc5f68515102a12ec40e400f8f0e236a004c00500320024051844504710026007800500421654009898d00120d1c0208013000a003c010823f166e0d1c0048019089e11341fc80cf004e25e442987ad000a03f40268194801300140098011001e00842ca801908ba08fc59b8b4111560d1c004801f002624ea00fc01f0d5e008c2ca88e5155e1b5a011c1b5140223dc4798c4302e6023439680790dae278c058805f013623b43a381d515b205bc5658af48013004c002800f004208fc59b8019168222ac1a3845d15de2164429869f1276018400f80090b2a2abc1284009801228044bb88648027003c00280210032004c5a0844d089e05ac030813513d1004e00b8005001e00841a38013047e0064011801f000a003c01085950d5e08fc00c8b37168222ac03087ad089a113c0b58a011886024404686bf0dae02c401c80250b8a15346098785042a047c09840258aa215b2011cec5047e35743378ce9024a29d452d85e10026001459b8011001e0064010843d17d63354035805101c208ac22e8d710b52021c1c48dbf0a1a155450d82d5047a22ac5778f0315f63da4227844d1f263d540d981af10ae01ec27b80cd0e0637a4024826b15c629fc7458a6301021ea403a85231d9a2d9c3cd8a9f155a2e545bc80df1142036c5978f8b1f0231344fa81ba80270064002800f0042165411f8b37069e004c00f8aaf0dae23945a0401f808e2cda009c005001e00841a783f90f5a08fc6ae866f19d2049453a8a5b0032004421e8f69089a16547c9845d166e16a47628f550366215c54b80cd1bd2015404c8aaf00262d047458a6b112e209c739828508c622540248061143639f456d88ab00f6294406087a905aa1c0c52a86e314fe3b34531852300ee1e6c5b387d30c8a1fac5ba88c119390066007823f166e00145a08023036222ac0108b0d068e007c50080190641007e011823f166e06c45a080111512007c2ca8347005e24ac04d4023800a008c4c6800f0042)) (q (ReplayFast.packedGroup 4 0x24164825d08be1184025800386e22cd40008b3906de001429888390592004c00182f28013004c1ce8002800f002459c400596762cd42a98b3d0022001459a8b390d8a1eb4001839d00022cdc28d8a9716820a1c2ca8aa30db61e1c0b98b05112221843b8806117d602ec000879104e60fd41d0841d0116157457c4005966a2cf441c83bf0006269c008800116722d043d686c509be1b843c58b3700c2126c5a08b39167a00440308b350f5a000c4d386c509be1b843c58b37152e0bd457d8839077e000403e4003968a11fc000cb410002000c0078b3a80032cd40008b3b00062cf42a18013107212fc16782150db22ce40308beb083a19f425f89d906de2a5c0b981e301762d1429c83930e8a0e840d1899705d1000e59e8b3500162cec59c800517d6000425f89d90f0e005c20e806106de1b0441c82cf042a001c54b8003115625e43628173017600344ec80050d8a05cc3f088ab12f20dbc3c386c112ce261c4c5801710720b3c10a800301aa0054162400d8b2a00645a28b0504222234146801b045e003200dc07f01a60e8436b815902ba191c5d240199672018410a83930c02058a005c00b000e2cf2005cb351676002c0088beb16722c3200bc36f0335002e0058013166a22ac5a388f51125004e59d80119672001459e400b9676) (ReplayFast.packedGroup 0 0x659d800716822cf4004800500021764001400196720dc400280010a22))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 22, ReplayFast.get4 done.1 0] = [0x40008000800500000804000040000000000002000a000000410000080000000, 0x40008000800600000804000040000000000002000a000000410000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008000800500000804000040000000000002000a000000410000080000000, 0x40008000800600000804000040000000000002000a000000410000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 22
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800500000804000040000000000002000a000000410000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008000800500000804000040000000000002000a000000410000080000000 (by simp)
  refine peel_all [31, 52, 58, 85, 87, 101, 154, 174, 183, 204, 206, 219, 235, 250] 0x40008000800500000804000040000000000002000a000000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
    exact (j13.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800600000804000040000000000002000a000000410000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008000800600000804000040000000000002000a000000410000080000000 (by simp)
  refine peel_all [31, 52, 58, 85, 87, 101, 154, 174, 183, 205, 206, 219, 235, 250] 0x40008000800600000804000040000000000002000a000000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
