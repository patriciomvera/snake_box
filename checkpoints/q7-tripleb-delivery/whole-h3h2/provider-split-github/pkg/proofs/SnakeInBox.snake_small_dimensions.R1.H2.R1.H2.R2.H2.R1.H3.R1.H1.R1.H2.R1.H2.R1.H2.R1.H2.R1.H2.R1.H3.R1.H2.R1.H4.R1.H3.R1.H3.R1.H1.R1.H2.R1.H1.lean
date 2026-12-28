import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21642b855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d21a432829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe15c27847)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8d6a236)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0xda1942682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17a2ec568ab)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x120810)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf61742d853) (leaf 0x12689c))) (.fork (.fork (leaf 0x108133) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11e80c)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c631c61883)) (.fork (leaf 0xbe15c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c54869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x13623445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762b4558a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10613d) (leaf 0x87)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbdd742e6)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc217c2781f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2644a893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x12781e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xda1ac3284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e434859) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11f80e)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x10d197) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb4d62234)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544a855)) (.fork (leaf 0xf21a433829) (leaf 0x132834))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3345686d)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd45a1246)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b232463889)) (.fork (leaf 0xe619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c460881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x107151) (leaf 0xbbd702de)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x13625449883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1c629c51883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcad8e240)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf617c2d81b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f2fc)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd259d338)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21642a819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15626c45883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61ac3182b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b63346588b)) (.fork (leaf 0xd219431845) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5a034)) (.fork (leaf 0x14227c4b81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbfd782ee)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635469893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1021f43d875) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xced96242)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17e2dc578a7)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1b432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc758723e)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb6d66234)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd5da4346)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62f45d83b)) (.fork (leaf 0xf21642b855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1b43582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0x1c61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb9d6c236)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c629451883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc9d8c240)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61742d84b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a899)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1a432845) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x13e25c4781f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc2d7e23c)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x112a23)) (.fork (leaf 0x16e27c4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32849) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c244)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623c45883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1ac2582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd219c32863)) (.fork (leaf 0x1762b45582b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d88f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1111e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11d88a)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c72869)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45683d)) (.fork (leaf 0xba16c2a81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1da1b435865) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x17a2d4568a5)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1d436865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc658523e)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422644b889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x139842))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb5d64234)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd55a3246)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21842c857) (leaf 0x12589a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x85)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbcd722e2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcbd9031e)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021e43a869) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc4581300)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842f85d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e27c4b817) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11a804)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x123816)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c440871)) (.fork (leaf 0x1622b45582d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da334658c5)) (.fork (leaf 0x1ca1d432863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5d03a)) (.fork (leaf 0x1be2844f81f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e195) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f43d83d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x122814)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742a81d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16224446889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1d432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f891) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc7d8830e)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xce19431823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x1b22644a889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb7d68236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xba15426845)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023c4778b1)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124818)) (leaf 0x1171b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b627c4d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d439865) (leaf 0x13a844))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb956b236)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742a81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x120890)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x110619268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3346584d)) (.fork (leaf 0xea1b434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x73066)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c71867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e88c)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c632c61883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb155b2b4)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15623445883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238440861)) (.fork (leaf 0x1762b45588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11d80a)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f636c4d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba36c6a8d3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcd593242)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12223c46889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181d9)) (.fork (leaf 0xda1ac3282d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f636c5d89b)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1a432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e434839) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11f88e)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13225c4a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec39863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5563234)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21a432849) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc738af)) (.fork (leaf 0x2022043c841) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xc21642b819) (leaf 0x12581a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbc5712e0)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10815d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a625c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcb58f240)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2444788b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x106a0b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc3d802fe)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb355f2bc)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043f879) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x19626c45883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac2582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a2334658c5)) (.fork (leaf 0xd219431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5b036)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c62865)) (.fork (leaf 0xee1cc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc05792f0)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19631461883)) (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1d239c728e3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021f43d85d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c698cb)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1de39c578a7)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1b432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0xce19431843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1722644a889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11b806)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1121ef)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x3703e0600b916c2a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5983b)) (.fork (leaf 0xb215c2a819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63d479873)) (.fork (leaf 0x19224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61b43584b) (leaf 0x133836))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232463889)) (.fork (leaf 0xe619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc60881)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xba56d236)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742681d) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21bc3582f) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xca58d240)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3346284d)) (.fork (leaf 0xda1a432825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc357f23c)) (leaf 0x17a2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2b81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb255d2b8)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd1d9c336)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15623c45883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3184b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5602c)) (.fork (leaf 0x1be2844f897) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239471865)) (.fork (leaf 0xfe1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbf57723a)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10617b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2681d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16224447889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1da394568a5)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344668c9)) (.fork (leaf 0xda19422825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x18620c21803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc6d8623e)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6565234)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x11e23445883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3182b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45582b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbd5732e4)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc217c2b81f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba354668c5)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4788b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c71867)) (.fork (leaf 0x1021e43a859) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4561234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043e841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x123896)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x105133) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac5288d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19a32c6288d)) (.fork (leaf 0xca18c22825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6704e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc157b2f4)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b452825) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x1021f42e83d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x122894)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1622bc568ab)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466851)) (.fork (leaf 0x1ca19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x14227c48821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc8589310)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023c4768d1)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124898)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3459f874e876b2a5c3938b3f0e490eb62638aff0991093668e824d1a3d09d613a8a9c868b0d1455043ab84e22a721d2c4d9160a136a1cdc84510390e6647281f486cb0d9454f4385846616d213dc27b15390e0e044865915410dc626184cb015613940fb40858106021451d8aa086df2a5c312875d0e5d0db611287910da21b32105ca3b144907be203840303ed07ae0f78aad040a07ac3a741ef83de082c3a7436b94d628d44f78a8086af20c44198aae86a728ac5ac8a26869f263c4c881f486972a742e48219037209c21a4c4790afd0d0e48d8342868f0eac1d681f2868b077447c8343923e07e2042c0850f790d0637589910d990cfe3ab8b3b0ea10cf6096812f03ed0cee46488cd03e90ce61d483a703e5077655088f503ba23e2191c399072a07ca190c39d073607ca18fcf211e610a461488d8086330a446bf4317852235f2189c2911af50c461488d78822f045c64a430f822e324a186c11719210c2e08b8c8e8613045c64642398472321a183c23919090c1611c8c82860708e46404301847231fa11dc23b18d10bfe11d8c6685db08ec63242e38476318a170c23b18c10b6614a8c0685a30a5460242cf852a300a166c29518010b2e0de8be484ff09fc5ea42c984fe2f4a147c28f178d0a9e1478bc484872edc153824317510b1e1538ba482ff2a3c0bf4059951e0162161ca95013e0b06230811e857f1a2453b8824857b0e8c0f942bb8dca1d5215cca9f0a960bf41ae42b78eb21b5c39642b583fa1954469864e8563048c54a42ab9b26365414dc2ff153d0a466ba80011aed09b663586df18d900de54a811f006e0492130c1fd11a223a45508259810601fa11ec38d08060bb41fd40a381462a6a11dcc5d044a317a11ccc7b18fa05f654d817c846f31ac56f8c6c837f325c64c81a7834e1c3c54b4117991208b4645410998620424619400b8016310c6188c33037e002c12f82951886045c5fb8c071832002c6228c21185506fe6058ad91819045e6198c3117da2b3c5f7400b8556045c14a8c0904be2fec1488beb04fe2f6c0df8239047608f412c823700163cbc7968b6a8017002c5bc4237846e2e1a12cc261172108f612c8b9e847708f45d7423984722efa0dfc26d1799045e14a825f037a09fc1478c1d183e302c6068c0717ee2fe45f68bef17ce2f545e38117048608ec5d38ba917462e5c0df8b94822f2edc5d88bb3022e0a6a155cc21185d0a9e1538b9303f62e52153c23b172d0a6e34f8a94852b2ff41148bfe84bf06f41488be8837b0a5414d825f048608ec5dc8bbb17662e9c5d48ba3172e06f45ca429b851e2f2214ac27f17ad0a46148828f04da2f2a148c27f17b10a3e5e08003178509fe5e781fd17a109b611c825f177908e611e8239175908f612c823d173909661308259171d0986130826d1e5a3cac5b4426d80162dda130c2371709097e11c8243175508e611e8239173508f612c823d1719096612c825f1e563ca45b3425f80162dd212cc2371705090e11c823b173108e611e8239171508f611e82431e523c9c5b2424380162dca11ec237170108ee11c8b89047608f47928f2316c108f60058b6e847708dc5be4239847208ec7938f2516c508ee0058b7084732dfc11bca8f16f5002e5458b6c80130024591800a846b0024590800a8467002458f800a8463002458e800a845f0024589800a800f002457d800a800b001455f8006845b001455e80068453001455d80068007001455c80068003000455b8002844b000455a800283fb0004559800283f70004558800283f32a445468aaa83ef2a3c5458aa883eb2a345488aa683e72a2c5478aa483cb260400541e192fa002a0efc88f000d07764468006839f216c00141cd8cfa001a0e5c64b0005071e31f8006837f184400141bd8c1e000a0dac0070c1a00120cdc0070c1600120cac0070c1200120c9c0070c0e00120c8c0070c0a00120c7c0070c0600120c6c0030c0200020c5c0030bfe00020c4c0030bfa00020c3c0030bf600020c2c0030bf200020c1c0030bee00020bbc0090bea002a0b8c0090bde002a0b4c5e7001105662f2800882af177400441558bb600220a9c5d9001105462d98008829f16bc004414d88e6002209dc47100110476236800882330c4c0024115861e0012086c30d00090416185800481ef0c2400240f5860a0012079c30100090396168800081c70b2c00040e18592000206fc2c70001036e1608008816f0ae400440b5856e0022059c2b5001102c60ca8004815f064c00240ad83220012055c18f000902a60c68004814f062c00240a583120012050c187000902360c280048117060c002407d82a2000203dc14d000101e605b800480ef02d4002407581660012039c0b1000901c6057800480df02ac002406d81520012035c0a7000901a6052800480cf01ec000406580f20002031c07500010186039800080bf01bc002405d80da0012027c06b0009013603480048093019c002404580ca001201ec063000900ee0308004806f017c002402d80ba0012015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15846b742c986260b242be8d5e859315846b642c7858e0c341478c7306090b1e0d58c9e854f0a9c185830305c631c2153c1ab193906fe1668537037e0b2415382c70ac915be76882d11da506be4c686d50f2217d20adc225035e05d40ad450d9c6e38e4286856e8a2b1d6428a4503953a211428142cb8b320b2a28bc0010a2d189e112847d02c2056a04cc1fd0176026403f461f953a29dc281461d83fa027403f448989ce122230dc1fd01060e4403f42b7856e2a5a30cca39131628921a0c2250681185e1fc8b0507f51856346878b056901ae035807707ed184e1fe8acd07ed18464ab8b3112bd048e091812686db26441b640b9845202e2307c7c11531183600388588c171cbc54b43cf879e2a82304c00110cd178611a85e081ff03fc5494607903e2a72302c81b1539180e47d8aa08c0323dc550417f82fa05fa169c00105a517fe47c8aa08bfb000c32245fb844a056a1e6c3cd15410f461e88aa087a70f4c55043d787ae2a821eac3d5154117e611687068bef07f403f40f981f22a4a081c103152503ee07d8a9281fb03f4549410182022a4a017c1fb005d0c5600283148ac708c42b141d983b22a5a0e9c1d3152d07560ea8a9683af075c54b45f5844a1b32122c245153509061208a9a858b001c1624247848e2a6a1afc35f153d17ce3958a968be31cb454b45ef8e4e2a5a2f6c23515010d9e1b38a9e86bb0d7454f400980122a122f5c821153917a63de8a988243048454a411f823e2a5213bc277153909e613c8a9c8bcf07f432745b190462a72277c81d153913ae40c8a9c85db00242f442cf89d613bc55640418082189c54b428f85da0b3c6288c531892311c6108a93026a2a546188c37184a0a3c605868b18190b3e1678c310b622a4c6108c25051e302c0618c0c8bcb0a7c13e45e3953a206c5a1881e83a3074454b45df864e0cb40f945dd8b4a05ec0de45db92aa2d444ad45d999961d8466645cb890607ca2ddc0090b8a17a2092c12515290aee3ac82ba8b7324944958aae8b6b149458585228acb15945da42cf859e30ea1e4c3c91de916ce1e48ef28b630b3c61e41bf837e2f8229bc53717e116be0d081a905790dce6f383731bd116b671b89211c71119e11c84670d5e04820e7c957039e12aa2cfc32f0652255a2cdc76f041207e42c6c00503ed15f66ad82391ab115c66968d111a1115be4938aae8ad72a4c07d8ad301f1155642288188a071a2440c43639052206a168c555153d0b2e17e84dc854705e454d42959536027c2d2823e84bf154c0ce85288477188c455423990922a741518a9a8433086c10c81f2846f0d8c54f41bd8ab2140a094c1fb0c39045e46988cf03e9042654a82b1159a04a2083c40508022ab206ecde7070237a2005c2370ad6045c11c827f18f208ec16882cb001606f412f829518b2311c62d8c0b1842041c6058c4717ba0374549410797ca2fe40848c0d181631246238bed17de041c3498a948213301c5fa8c05183630ac0848c3e85970b2c60a8c2118510b4661082d1185631040058c5a8ad706ac6514237996e32d42b58ca5046e329a2b5c27f18ea0c1c18782ff8356328213fc2ff0ad60b3c620827f05a230b22b5cc57059e30ec6188c3318aa312456d8c46859f09fc6108c28851f090c608427f84860b2c60b4243859e15ac2b7827f051e1594121456f837e2f8a2b5c53717e515962b28a95176618c45d845659762015c5d945619ace001c6b4455f9b4200146d1455b9b5e0cbc6d845579cce0fc473445519d8e14d476445479e2208d478942d99e32002478d42d18596306c16c853704be2fda165c2d10a8e06fc16545478a6e2fd20dfcbdd15322f7c1c18a928357325c0d58c97037e2a7438a8c9883572a5c0d58c98847f08fc54d454188ee0dc229eca9914721b743de453797da028c5f7451785ee0c9c16945158dca1d4a287c09703ed143671b8e39081224b455042bd873e0af2124c249153514161f980f507f1140e17e84d28a031ca454b44ff953e118427bc05106b9069e0d387151539134651b8985145909c654e820d0372173c14f8270899f05e411f44c18a66120426144bb89ca139c0fb44b9818a03240f944b7892e12540f944b58a5a14dc55644af953e0fc41b344ad917623140fc432f865e2a7a139c27304fa2be441244ab91ea2a82250c58508fe15fa24ec34307ea1266494892f03f112464ae8b3312bd12260b283ac890f0cbc29144798a4a2c2428f405780ae2a7a23acd1d04ae347a239c08d03ed0e66473839888e3225c0fa403180622a4a237c8e5112e255a1e4ceef1de20f2451e8aa088db0efc511436186c22a7a235ccd119cd049e0938a9488c72a74385882288ab122c228c54b0a39111e47e8aa0887f27dc21b443b84e62a7221bc51d162e14821f6c54b07d9109676d82311db9108e57a8272881338dc2048e38884304a454a441d83f221cc47e4123952a2b2c091441b9c16387a117ce73045e39d220ccefb083108ce1198f04883308cc78143e387c62a821f8c463153d0db638486eb06d90fbe5288a4b155d0fb623b851c87cb1e2436641818aba06021f1c3d315fe0f521efc75b0ebe2aba1e5c23107950f6675684e91d5d0f2e29584e10a86158a1e4ceef0b163bc2119ceff04663c021e3c7a10f3e07d21dfc8e3077d0f1654e821107550efe47081f4876f)) (q (ReplayFast.packedGroup 6 0x2a7414e87008e9728ec30747498eb207e23a3ceb507b11d162c383848e8716242f0470f9c5638fa121cc2104850c7e141870f153106fe18f8041037d1d066e28dda8e7f332c3bb8ccc80d703fc07d806b008a07da39ec0ff008a03ea39dcaa1010e101c1f141f1999607c466647399c6e105c71c4737952e07dc0f6803903b11cd62d282fd07e62c441ff44db89ae2c0c26d47339d1e3a82398cccb0ede3332397c1270a0a0cf2396c12f1529126671b84991c71073622381cd09550a5e14b82a909c51cae106820f03e51ca604980b883332a74141819904e91c9e665876719991c9674e83d90cd23a9475a86fc8e47360c1748d84888b396c2228e5c8df7360c43c8d8489c7138c37d47219a3a1fd468f471f850a0a04556471d81460fca38acb2511611c3e36e8a96828331246238141028e07da2fac5f503e91c2636b85f88e0f069c54b47059c5e390a381c0810bed1c060d983aa878b0a7c1e246ff966a140237ec66f0aae08cc31d82ff08320c3a37dc4e115591be6384870d03e91bde67d8d108c4319542f3441d862a07da094c6210251071e45581c711650d1655083450686195c20e46f5868607e443986028de70694378c53308f11bbe299825e8ddb199c2f346e98a8a14a2373ca9d05020a4c13b40d7952a035c14f811e8b1729242c58aa08dc72a8432b86b288c720a423146e1818e032c0f946db83ea1b2409446d98b32169c51146d390521c2c412469f8b0a1a7a0ecca9703a62b740ec46cf95420b9420183d68d9b152c54f414b837206ec15e41498296052455646cb8e360694275460789d62d0430346c98e321c5c0fa46c78e36147a362c1a103e51af622b80c1085d1aee389871103e91ade311812888fb11f423d81f28d6b2a8432a8a470d672a8443b86728d63261c4c481f48d5f21bc30446ad8b16161451446a98092013c08045a98b3a16a4511415b841a056a352c9d113a607e2350ca39144902260448a92849308e414e8606848f2a6c1238ad104911a7e2c58a248b9712042e5469d85f60b4a34cc60504222a6a349c217042a07ca33fc2dd05a519f6141828d0c0d07b60f481ed03ed19ee34085e6888b11144b88aa08cf30cc419981f28cef262c4c681f48ceb390c72284091c56383470b42df85ba0b7c339caa112ce12aa338ca9d0e1620a42f54591953a1c6434784ea86d7138c2c884dc846b25ac11a883306d518f65498103159203f231cc5310636148a31bc5a502f2134a31ac08701fd18ce7468ea286273a0c72f83128c5b38ec72646299c2638b22d5ce131c4d166e6f68e028afb0aac6eb45659b82375a2b0cdc11bb9156e2b0855a8abf348c69c455d99ee34322a8ccf71a250c261848ce6835706ac66145479956330a1b1c1ab19790c466558cbc86070b242be8dee85930aac2af8dd885570aac16483030622362a155c2ab1b850b261b182c90c7235421b1c3210c6e34ea190c3210c6a3492190c3210c66343a190c3210c5a33e2190c3090c5233a2184c3010612334a180c1ab060232fa12cc1fd00260c8412c41ab85c206ac65641b783662a740ce81b706c62a5a03fc1fd018a020c107807e87cb1d9c100859a87132a7438c88450d0a2062159c7171312089437586d507c9016e159805a854f15741c4421f8b56087a121c243186e0a9c2a88c4e85c3090c170854718710f262b283c8884b109431e466f8aca18f2336ceab1d7519ae7558eb88cd33aa475c46659d123a62331ce891d2d198672b83188cbb38d4724465b9c66392232cce351c8d194e7198e468c9f382c710464d9bc637e2325cde51bf519261868dcc8523351414846479a8e0a42322cd1b1a61190e6778d028017002c66f464180163372121c6410486304a320cc0f184d0b6678482d8861f3c1c16c43079e123c3217fcf071e1909fe13f8cc6858f09fc662400b84fe002c664428f858e32ba13fc64105fe0c3c183828f04fe31da320c2c7196518fe1638cb085b33c2c16c42339dfa08ca1e4ceed079118f677583c88b673ba42d9463b9dce16ca212cec50849159676184248aaf3b042b245379d7e14da18cce6506310c5e7318316845f398411785571cd908be1178e788afb37542afc2ab1b7d0c366c8830c8617363c18543059b1a0c122adcd8906050aae188855b0abe361c1558d968abf157c6d2455b8ab636ca148cd5705210b8e6aa82e2859b354c16645619a9e0b22188c639062215846a6857d1ab915862b08d6a8c7334dc31bcd210c6b342c319ccf50c5b3394314cccf061332ec180c1ab19510b8662682a6835715440d58309060231bc62582e0835706ac64d4551986a151e6078c22837f2e8c0df431f974206fa16cc31f05b2151c78b42d985b23c7a18fc31f0aa2151c78a455185b23c72212c4251db215447674425884a3b8a2b2c5651dae15447664565884a3b8229bc5371daa15447654537884a3b7a18cc3190aae39c218cc22f1cf90c5e18b85571cdd0c5e1178e7a86270c4c2ab8e6a862708bc73b430d861a0c4c1558d9e8627157c6d6430d8ab636ea185c30b061a0aac6ce430d8abe36aa185c55b1b710c16182830b0556366a185c55f1b510c162ad8db686070c0c18282ab1b310c162af8da68607156c6da429185220c0c2be8d64860715846b942e386320b8c2be8d6285c715846b842cd862e0b342be8d60859b) (ReplayFast.packedGroup 6 0x1e3440a867087cf20dc54b882315310e064b6841f11662a7c025838106bd0f860f78403065e2a7446e83e71526119c1f383e10d221a243968a95024e012c54f446792aa2a7c4bc8a95067a012c23386070f1a2a6241dc98b0d5d20be440882e8a7b2a6454e878d0a7a20543384837854605842fd48339352267a40ec81d0bf51abe44b86ae905f220c269481f903e148c0d08a971532208e54e878d1052178a410c203040e041a40fc81f00fa148a40fca9d0d122a5429181a1152e0f0440f878d1531207e3388a98901701f403d880a903301f403d8a9d153220a4416880b8fba075c04681ee878308e41e0452b8b922a7453d85b70b8215b42bb8533152e14ac40588150ce22a6240ac239108a2a541e0c3c11535202e3c68a988a572a642998a970a7a07bc54e88290f1a2a4c29588188d5307d41a78881112e1822320c6910d5114f60b58a9a8a1307bc0b643c1813e08fa044c6910e5a040a022c0450a66011428485c9153a29ec2db85c10ad215cc2bb8a9d152e19041e08089101614ac29e8a9715322064549453d8a7a20540af81ee902b17ec26281191029206608381430bc602ce54e86910d12041c40c8a9d005a18f405b80b30e162a6c10a859d048a027c54a88450d12209240cc109047219c240ac0a503ed1fb654f823706ce12bc56385db07371a2454a4045878202242e48a9d0ad215cc2bb880b0fda172454e8a7b0b6e17042b48573008a190454b81a115322a4c01c88090406081c0834045953a202c1e08089073606840b084c30a7a01142f1869110290e6e54e880b07361cb42f1439b952e0e6c40c8a988fdb207c54b86410a7a130c265815f0fd9207e0d0881d0bf605b40f7481d82ba07ba40dc985009f29545174045809e01140ea472d8d121cb45494819953a178c348881887372a74385839b152a012c54f4819953a1c2c1cd86710472042240aca93152e00e431e828902c20754103810690231f8454d480d952620a44168a97007203f2405c78d15312026414882d03a5201608480b3020d20060b681a10bf513360b284e709991ffe34783988d171fe401b850503ed030e061868b15291ff652a83bf145d077e54a81250246024c02584ba838f22cc0e381df03f11bb634186ec8ff7084c54d47f9952a04b404a81248dd314ac374420987160334229877e8403332c6668201041207da3fac461013e0fca053c1d1014e074a3f8c13102662ab23f6c11903ed1b4e42286d28e4b027430d472383460742170c24305c204d461846fd95420f3458683ce883f25b41f8841f12bd0a562f5860504721a2414a8a9487371a241cd4661845a07e231fc6770d5d15be2b787248ab715bc37e43c98ade0f22222c4450cc10c4e3918445062514de2b78536845f1114117426d84da18fa155c6fb0ab506fe13686fb037e0aac6ee43058df60c12190c26d037e0c8469f430b8df60c2a324c6fb0c910b1e13682c6851f09b414741ab837e09b40d5427f84da09fa164c26d0df606fc164457d837e09b437d857c860706fc13686fb0606380a1b1c1bf04da0d8a3f5c1bf04da0c8469c430984da06fc184430184da06fc18042e184da06fc170424384da06fc12146438016190a337c56f0cdd10962b784248aaf15bc2ab46658e461992331c7230cc50c5e22283168633111472c83188fd31c8c74247e78e463a1a174c87905d22a823f2c5a10a92117415785c305d91f8e549812f0072040a3f0c1790bf51f7e34188e712a91f760e8804903ad06b60d681b103e510ce55082e708660e2c1e745558aaa2a723edc1a7034a2a5a3eccaa103ea1f1c43684aa8faf06e40dd81f28fab148c57785268fa715c46788cfa8fa31fdc3fa81f88f9f0fc44bc8a9f05fa0fca3e6ca9508c20494158809b00a207ca3e5ca97050606940e847c982022b0407f46018c022d3c2ff47c791ae23640fa47c5952a030409247c3952e182c59b85008827102c2098aac8f830e0c54c47bf954210d41f14757908a1d5a3dec67703ea21c44cf47bb8b9e174c4ad47b5953a06cc14e82788f672a7414f80bf04ed1eb60df826d0602176423547ab953a0a0c0d2827a8f5322643d3c96712ad1e763c68a9b04260a7413d474786e6376c6de8dc48cdb1c8c2228e8b1ba62a7c6e38ddb1bee382470d8e2f1c86394c18b8e871d2619b47478e85045e393c71f8e2b1c2e381c6f88df306e636f42b2466d8ade3a9c3a3866d084a155c119863b08321e82320c8291531002e13686410f4e32e43d1879d00151e9e163800a8f4707c465247239cfe1214740426d98d631b4391826d15311c8e0b38a96837f06fc54946fb8df61c8c5504445888a2a4a3d0cf0f05b11e76147827e8deb1bd45504199953a02fc15281988f371a1c31786b68f332a4c0648283006603ea3cbc5d9194d1e5617e83bb8a96134a1d9c3bb076603ea023c047006200ba3c3c96d086a1842367c73b0d9e07da3c2c3f112f20ff23c1c2f50806184a3c0c86910fa182209acc49026a311a3bfc435085d033e06780cd12ad1dee341868703e91de607880e9079d1dde0288775806600ba3b9ca9713da1b741da476d85ba0be617c82d28e9f1d64372874e874b12ec1d2409181221c0a3b4c5810afd1d960d285330a3d1c5638a88b286f30de40fb42b7952e1d6436b82b7164a182a3b1c08301311d462958aac8e03))) (q (q (ReplayFast.packedGroup 6 0x962342c78f15311a06340868503e9135654a8457006d06f60de855905fa2c5426a484d9c363ad47178ea51097390c40484b083e3329c2a38a9719aa335c0f88cb9062121264df8e9c88472a74066828304eb2a742118274878b0f1454e484390da045c30446319c7e39042d68e230b55015e3188057152921061c988d1154120f646e897912a919163228d151a111ece10887b29077004400b82bd05ee114c1f948358ba629dc21d47e7819a199606186048633379c4618de884e709cc302430586321992166c2cd06090b1e1638cd88df709fc66d46658fce1992186c7e71d290c2e18586fb061a373a408c30b1b951ef61858dc8862f395418b428d8f7a0a3454947bd952e20d454c476d946e1ef214acb4d05291b7e00f86de8c7f062c31f45ed8bbe07cc2e585ec8ddb231c32a86ec872b0c941ca876c90032344408479b82ba20023bbc70d0f35008e08d8023021e18f218fc0bd0eed0a1e1418287063e17ba231c463153919ee3c586550cf519fe23d82fb0cfd09660068258906f239441d482f89020e3416e851684f309e454e46018c022a8206cc20f01b20e8c30e46078c0e2a722a3c26d0a8d18d631a8a92905b2a54049812490570a7c54d482194aa28b240fca95024e2b5c090481d947628a240cc48d091e07ca40ac78d1449204653b81769017153c38f48099ca60c5a0d8c1b1100b014c01747fd8a76138426547e980a2049a331c45b085d034606880d303e5030e0618a92888b111433147dd86fa05a455647c986020c2423581f11971108654a8125158e10823e0ce3f045f1fa4727822e8f53259c2cf47498eba1d223d3c05106c918b600f801d02822a4a0b4cde70c5a37a20acc16902b204921becde91bce0df454f437f86fa0dfc556462d86fe2a7a189c62d06250fae1f58e2288e3226423845cd8b9a29ec54e458b8b162a623a8ca95053e04920d1c19f034607ca39ec7c9152504fe271813f028a12ea394c11503ed11d66888d2685c32a4c61082e0849b11d41268aac8dbf0cf439442cf826204cc167833c8d3b1a2432046918a5e1d42237c96711a21ea423781f489430e3c2ce84a084f309e456a83aa842708441098a228c8323744bc85da86c32a7c11b8b0106c117b617b838d0cfd134652a84d08ae723443d3453d891a1a72267ca9b0b4a133a29cc0d10a55081e68e87d11a3d074e54b828303a5013e1a7804e8407080c1038aac82cf059c36f8a968a57026c2fb451b817602f40f944b18fce3a4a1f3c2fd0c2502de414882d152e068405b43c7905627ac2f6429588de255c44c83c6808b15dc2b985c9153a29ec02283e7052a12c2284c68f0d1a07d2258ca9703421f8454d4295944217242bb8a9905290a8e08f8ad3024102ce54e868f01650a5654e8a7b10521c2c151829487cf288403d816115322a5c54e88290e160a52022c5750ada01142e48a9d044a0f9c3ff8689152a1a3c34681f50ae615a42588a9f0aee146c295850900fa1f8454d452b8aea15a42e48a9d008a08941f387ff0d1e1a340fa84b1112e182228dc22503ea2a7c03d8509112e1822284c509105e152a284c29b0c2512c634782250d1a07d454982e910da0ef21fbc3f916020fda1f3c5c9153a29ec1f38a9902c2208c54b43e78ae615dc1f385c9153a29ec4118a9887cf2a5c0d0881087a30bc40fb43bd95420f5c56483d08167061c0c183bd153902264b689568093027c1fc40458b922a74022878d1531011604480b30092171c0228aa111a208942e48a9d14f615a42b987a903ea2a844b388d1153228ec41186b50caa12ac1f38a96895f012c0914089816601240228aa10b922a7453d8a9d0112058454c8655077a2a5a233c7c115250f9e2998879098502de54b8539016d0ef641486bb0c090e06257895a82ef1e3451d8a2e82c7000c07ac41103ed02de01f81d08167225c02485c7008a2a8446885c9153a29ec4b389568093011455085c9153a29ec2b9856d0aee15d434886890d1e1a3454980b3069e2a6454a8225153a1e3451d87fd1536027c05b823f047219c454b81a10bf605740248a9e816f2a5404f816b153e012654a804908c203d40fb833d016b012c09340b38ae615b41518795153d02260b18161152e2a64414878d147617a2026c09f153501263fa8a9a808b172454e8a7b0b6e17042b9856d0aee0114295804d0a260e0454e868f044a1a340fa8a930ffe225c1de807b10321424396846702ee012434880b7016a107c39e404995321e34024828901662a5a024ca9d0e5a1f74044867100920f9a233c1070a8a2a7a1dec5fb153a1a2454a8161152e2a643c683c10ce10e0602685130a56172454e8a7b0b6e17042b98577077a2a644118a97152600e41c043bd953a0ef454c8a9d0bc6208c4168a97101620721f3c23905890f864408608816b1cb43448691016e02d4044802d05610ef63c68a9887032a7454b882115321e3440485e2809b14ac02285c70b922a7453d85b70b8215a42b9856d0aee15d440f851b103e013418d8a9e809b207c41b8a970a7a0f840f7832f044a2a741f387ff0d1e1a340fa83bd0d122a5454981ef0e5a1a343478691080627b4437863f05360e04320806b02020104016804d115620144b3856309621bf21dec467077a1a2439686910c821cf4080802d009a20141e54467953a2a5c261807b1532) (ReplayFast.packedGroup 6 0xb324bec6eb035d25c63f8863c88d711ac2a8496f99e21faa387c70f062d25a60eb8ac103a9258e229873483e307c447a48f99be623e20a9c4e312c5053e0a9814f155915be404822f060a15ba4b1c84f099511d6235800508ea0802498cc49188e24c40a0492788c2249a4b0c8731252228a265c4cb15ba1312101c20303ed257e11680dc926724cc54a4949800a1ae23b7c6a70c290a8e1518a9484a3347468f82510edd012622b80488e633424693860b040e1cc4235494780662a4a4a2c28d0bc5250e061826f09d524fe20684151559050e0a1813e870f226c1c348899a82222249eccd511e9067e0cf82e2924f0ea4493493b812a105c1fa493787ca3332454c3a9115124d66f888f892670ab41614931845a1ae2497c31108d524b6036807907ed10ae1f8842b092124ae4b38610924f026c1f948bf88d633f2330c46b0ab90ff60f783fc8633379c6f48319117e2aba2d9ce371c721ce433044198b66106245ec8bd0b3524966e38dda8cc324bc33049239c56247e6f888f91c2d1d9e6658ccd040208a43b3450f9c561f021fec3fd07f20bc4287491d9a7a0b3248cc46b19fa344248bc2f707e5244e04f885e921b0bdc169490b874e14f2457c8af03e50a8e04f82a2920308e427548ff867a108233dc6810aa9199e0fa86670cf515564228555168e13ba2bec57d0606166c1b9c3731b7923f62b2859a91f721b41f048f1923e1802423c2a31529205651d881484ab347412a8d1e8013211c004482b953a1a1441583aa90b3216454d48cf8996131c2c588f082d732e41b1816a8edf09540fb44999c6e104471c416b88d61e5c3e441639c6e38e439c8163093105760b5815c8ecf1d9c3b781f8918734746934769812e0fd22c7c7910f261f62018c58f0ed100be018802e915f0ce428b463b8c761062427c5810b062ab202cc05700b119d646786748adf233c186856e8f93230c45787c88523213c46782908cdb233c427866c8f5b230c45787ac8df7233c2b7459b909e166a0dfc8c3115e1bec0df4321915e230c190464f909e193a20dc84f083506ae45781aa859322bc46182c88afb22bc461857c86c722bc1b147eb915e230c3f54309915e230c1844301915e0c02121c8af048511ae461846a8c87230c321400b9186002c6778d048467233c1194419919e106247cc84f1c0d23de4618cec91eb230c6754043909e3822017c043005d23ce0b085fa91e3059c2f448ef853204dc41648ed82d617ea181c8c3109e22bc6e9830291d707bc55048e98bbe0fb2470ca391029237e1f8897907e90f561c988d107a9046608c80b103ed1ca603b805d0e51236622f82ec91af21dc451416d82da05760ae85fa91ab234440e48cf9dee169c77c45719a2e15c2462c6c9108a209234fc5850b161a7c5af8a2884ab095454d48c399c21a1467147d39a1234543e948c189623a92362c1a90d8922f62b2855f8abe0aaa03fc09d072201fa45dc1f309720ce430e48b987f62b441fe48b79a3a094468f447584aa33c468f8cfb08e91106549808708821cf245ac29f034a0a0c05f85c904f91b066248c470d861b0455748b1915e2a54619813506010b8617088af9816030c60647fb99fa344430546858ff61a1454e4859813e2162456c7bd1bbd22a604e83f2914f1e243c581f4914b11fc2e486f291472a844b384468eef22643bb4723952e00cc3914661882224a433048a1952604bc01c489585fa16943fa4893880e025430b4891953a1e342f1488f813e220a446c2cd1a4e34f2441c88307e5222e244881e91072c341fa484d9106288a40fc1ef0f060fe404a81f68c4f017440f455b82c2130a171c1790c4d0b3637d82cc85231bec3228d17052234ac3248d410c9a0b8c20d87bd0ca6377c2228df50cd23824426855a85571bec15548898df60b8a323c6fb0c8d221e37d829085931bec164457d8df615f2181c6fb0605221617e8a9e89572a8451d84aa91072d2451644cf899e083454d447d83e6058423e46618cc207da23ec47d09760eb2045c08d0116075a14eca9d053a0eaa269c2fd059602942694881953a17243da4751813e1d4201cca93007218f21c9c39311aa2a8243fca9d0e2e140a43ec47710f714cc291487982f6137a031c06300ce0fca037c3fd00de0fca43ac5990b4e28aa438c399044a17b2435ca3b1196289a434c3290aa610da105c8d104151e8653b88dd144519d670b8e310cba1114334866f04661e8420c863b0aae3ad475284b11012390c33a88678b5a388a432c7390932000c25d47d18fa22a623daca9d0f6a2b54380477d99961df466647218e422a62305cd2919e215721bcc9790c1503766f38de901ba0de214ac2950f3e1422305c77b03ea22644ae45f18c162c942f8416782ce2a6237ac19303361bd2431ca990caa1e4c2f4486194ee1e34369485f95360a7c12280a1047d21761dd854b014a137242dc54b09bd216614f823e8d3b29dc34e485781261082429c793056908de54f8367158e08da256c7910f2607d2158cde7095a37a2076ca9508b6014401780ed05611bee6a5828d1a9109fe37d827f10a2330213fc27f19b121466658ccd15e632e2427cdff1bfa0e4c46a8aa08d7f3ab42748eae8d731ae435f81f8811310d4044478f885e10e42188aac85df0bbc169431f83520c7a2b5ca93088200fc2b542598a36)) (q (ReplayFast.packedGroup 6 0x4b44bf43bb813609621b8c0830e790b6e04d85f681bf15dc14a8407030102962998370805f013c2bb85c915260a543628a9d0f1a15a42b685b70b822c6c2e68407080a011428d81f303f600cc01781ef014a1a342f180df051a14b44b840a595262a743c686c9014a0f0433885eb051a18f4053852d0fe102960be80a5029a132a14ac09b04b1060602281f2809f2c6c0278017002200544578a9e82ff154c43d40f7947203da027c04f05ba2a820bbc63f0496094c556414d8f1a07d433b86d50be903de46e881a81c32a743648502809f201416d804e81bf2a743c685e310460a34053404f900a037c2e388d1000215d42b685c9153a17344b38295009e03843448a95153e145c54d40e191a2259c4ad83f107e62a6405182b508de2a6c04f887f1529013e2e48a9d0b8e259c468880501c2037c17485750ada16dc2e08b1b0b9a26cc54f8a9501ee171c2e48a9d0b9a000440282e905ba23444b38295009e2a6452a896711a205dc4b784ab132225044ea404f8bb61a3c0278a3b153103de1dd885d0a9603dc3f684dd12062a7c2a580e1029a067443e414d81c22a7c2a580f715260cf4061896711a20ba400b82dd1532180c255892108ce1cf40a6844909c6112c14481810fc605fc4ec81f69207256c230835d0096240c0fb809507fe0f0c3018a9893b3092c31f49d58caa11ba402c575092a2a7a375c6eb0be9145e2ce87f48687110c1a14495892a145a034c07300d20fe20d6c1ad100908fe0be823e93a7007400c809503de0fe24d8c38d05f6184a4d5c407012a04b405c498d80ae0ae24b4c5a507fd0c86170826d198224f4190491b952e1c2c15b4663886a198a469c78b0bcd22ae23380830c0120964d58e9c8fcf14b4290460f8cae183a3e1cd090fd51e864b48a968e87121423f8a2683db0b940f64711952a30cc09a836286cb11dc2a6852486bf2a7c1af8b0906c91ad655088d30d69080610085d9152d02c605880a504811a6652a87a08a7f210420183bc811b02340568240868714fc3a141cd90ee0734223891b06861d2431287c2836f06dc1948a9314ee0cbc4b388d10c2226a454d460793da22aa0dbc1b71532181c242820a8c0f06dc54c8a770c0e23444e046078bba2a6a2cbc4bb0b2b0bcc26e41b7836e1e3454c428192ce11c430841b7836e2a4a139c4f309f21fc20dbc1b713522a6a0dbca7704e606dc2e48a99105202cc4c68711022e181a0dbc68914ee154c54c81b7086d09ce344847f14ee154c2e389b107422a6441481b70fce263434c88250dd22a6c139823900620a042ca84530f1d116622c85970b751dbe17984de8c0f259c34486110c0e176c3b78470864b0e7c19249d18836194a0f3c19d03da079a4e7c31f03e527362cb846905d9272e1bb856293931d742f949c79ba60a424e2ca3b0689270e17981f684171e3453b820a91b3168c46c49c18f1a26fe51d89929377169417e8878903b1e3440e49b5845e248c71f44d19196134211dc899047524b649681f690f7067443d49b392f21a242ed41c788e2071a4d8c1a710d1199e29a852686770cec33349ad89ea158a269c59909a526a654a8055055a265a4d1cebd0aad229e347868d0d5d16562ca88d88c0b20a44538604933b259c238895c90af0d3c1f04237952a04b442b40f781e603dc11b49998a3612ba4cbca9508c20a8a217c453085d26563c688291319264e5148b5f144920b654a812d105926363028b2f0bd51996137866493070b844c148d594ee2352458ca93184222c24c5c1670f9526266fa80429307151c49e49818632001c3ee48ab90ee22aa4a5c47f0de124364a6894b09d50c96192890c8df7037411482b085b33a2c32c8e31088a1bea119c23305b1212e43686728df7212c37d497f812a049a2bfc59d067215fa027ca77009e1a344ad496f94ee295440089571322263c28442cd9a120b32478c65711e1080e2088202862f38fc18b46638182198a211ca9d034a108a4afc8111bbd230e72083169087257c15846b1842e02622fac6c90be91abe35886af03e90c3e54a80bb10850bfe17f830e91531674454447588ea230a35ccc490d72311a49bc0570ea523de1218310881b37d43a54149989205246234203882e1034101466d8abe19b2443c54b153d210e04d81268e6338c4721460b8ac223e46e985648c07259c4518b290c0511d66848a9b0e6211d4305432b926e332a0efca95059e077a076c0cb065603b212cc013002a0962323c897031a210a185c6470615193e443830a8c93191c3244307910e1922119c233060d0bfe11982fe8087010c32748f5808638723a5c0431c350b1e16388f684ff09fc47b461b99ae23d21c1ca990bee186c1c1874b154122ee39588ba8cf719ec54e458f9692163a34cc6850d3125864b08aa08aab155454e482b8f1a20aa45ac21111691bd60da86f490c31a2443047b38f662a724a4c4850ba6149236fc4070b4a0e2c229809705fa0ffa31fc01d0dbd11ee0c3863e866b0cbc19a421d8d0a08721cac47b07291e6e247879a8cff0e3433f411980f20462155c96f0555240627c84fb0679035e08f80d712011f1654a87f10f8912be54a812f095d18ae02b86da825318ac09442eb9892311c4a4814085a70bac16948ef851a0a0c30247eb8fd60aaa004ca5d00111fee4778a94864334243fd42cd8642) (q (ReplayFast.packedGroup 6 0x2a52295c1f50c5e1b6a163c2c7199609fc1478ca7194a2bc466643bb953a29dc2ea4321830a1baa184c3bb153906b61848320802300440d6451191a214fa04dc3090135062e0c588568a0729dc2b9416f930e05ba277c5591375138e4ca8a9c89bb23c4550400993ea002224ac8c911f5124e46b8aa0873b124c10a87e0870728ac5ab8a2486870e0c54e42db873a0b6a06fc71701bd086e04389aa81230ea410d80c501210a2e1458342874f0e9c24a431f865a0c7a26cca7b1285134e0c3864688db061c0c68a5508d9006e00d801904011336010801d04010ab62d283f483c705f40f1875281f7010407d4249855a0e6c124449194722a6223dc329153d11ce0748a9288df041c49f844f8c062a821aec2f502e60cf201ec367007a0d72215ca95013e1352211c51d15d6149a20ac5310fa9077e3028a9c82d705ac0ef43e18fae14721ebca9f033a0cbc2a9851c87a7137457284d8879f2a742e78422838b0b9426541438f1a28e4515413f88ce021c25d88ce827b04fc0a1813d0975070e0e281c301f50f0e23b84e307590ef6096863485ab0b5417743bb853e1cac1d5438389de2d1c2754379810614e21a0c3f108a6176a187ca9d14ee1e34059860485b7020c35842cb8a4e1f5414aca7b153909ce718865d088a19a433782330c76155c75a8ea5096220242048e42802f005c00883390b3a0fca12cc5350a3d080e49e85d903e1079e0d2871b1539077e65c8a97194a176449741cf8bbe11520c0c187030606141bc416f90de0f820a9c77706da07d2093c68504220d4a022ca950266113c092402f805e2a5c2e485cd153a011454a868910462a62022c5c9153a01143c68a98820b16b470740858b2e07da022c5c9153a00bc54b85cd0e162a4c2818a9f0aea15b42bb8b1b08c22a6441480b3104602ac3328a9b0d1a08e41e0809f095e08dc1228045014207dc17883ff020a100c29583831542119c04287b112ce1b443ec4105953e177c23082f1020a04543d388ae81bf1e7c1a040ab953a1e34338409b86422472047ce41045d01be54e878d0ce208e4122406391a22a84172853e805f00bc54c405f80be11ca017c02f153d013e043873c805f018c2e48a9d0b8e01bc0178aa11526013c2ba856d0aee118414a80f3001e060406f83ff05f901be34e8a9480d32374354402f8b8e018c46e85c9153a1e342e68a3b005e29545178991131e142403486151222176a034ca9d0f1a237451d8a55145e263c4c8850908dd00be2e380630b922a74034802f1636152c165810d09a60bf451d806311ba172454982e9153a1e342ba856d0b6e170423082cf00de02541ff8921080e228a037c461009e15d42b685c9153a171c2e6804503ee03cc02581fd01360c3c07087cf0d12225c4aa40698d3a2a52031ca93005e013c2ba856d0b92171c2e6806300d2023c23082fd124e01bc093408f947623441748a9d0f1a2a54344887f13aa19ca035c415040501a62e3806311a200bc2e48a9d0aea15b42e683c307ce0bf454a87850d12176a031ca93009e15d42b685771542018c230829513a6049a031caa10b8e1724549802f05d22a743c685750ad215b458d85cd152a1a2443f88450a060e2433e83990bb60fc404780ab065e14443c38069008a177c041806303fa1b241a78609053622a454d406389a60bf4031806a824f011407940699542101c03483d281572a542e68b1b0b922a743c685030a9614cc05540f38bbe273a052c16f03cd023e08280f30f0900be017808f12ce2a82047c02f12da15d42b4896707ae101c0228a93005e25b454f804f0aea15a41e780830bbe07cc18f8a950b922a743448533024d00be54f85750ad215b42bb808f11a223744728aa1014a2a5423089d3008a2a4c1de82950bbe00ba052c08f11ce23942e48a9d0f1a1734070408f8b8e1734052895b153e167c04783f11526054c299812682a72a7c54a831f0a66172454e878d009e15a42b685770b6e170458d85cd02a603dc2a584cd015613ac54d8239039e12bc11b81df0b2a07da0e7c0bb0a361b141714153952a15d42b6818107e60bf2055c71b0a45023e2e680a5153e167c29981530b9a2c6c2e485c7153e02942cf8a930ad2132c29984c30156156c4ad8a9d0f1a013c2ba85770b6e1704047804f153e0c7c0c0408f863e146c0f981fd04b217dc0478aa108ce28ec0e780e0811f023c1f88a9d0f1a221c2998a9d0a462a6c36584af047207dc139842082a72a54093c5c9153a1e3458d85cd108a1b2c2918886811f023c38140a58856013c05286c50a662c6c4438522823b14cc2ad40a58b922a743448a951526030c2ba8577014a28e41dd82db08ce1aca052cb1b0ad2132c29984c30156059c21585c9153a1a2454a8a9301862a7c3c685750aee16dc2e080a50b922a745498689152a0c7c0278180814b17dc3818085014a1ff4167804b101a10840938a9b023a0a640a9442b8b922a742e38689152a2a4c0618a9f0aea15a42bb8b1b0b9a0cbc2838491085614b423d85c9153a2a7c1968689152a013c0c0447b8daa1a34347878d044a14242ad847b121217d236ac5df04b217dc3818aa108ce28ec35980a50e5a02d22faca390cee28ba296ca9f065a172454e8689152a013c0c08a9f0b922a74197842b0aea15b41f982fc8303025404d818088971cbc54a4449952a) (ReplayFast.packedGroup 6 0x235226bc17309ce135a2d0c72b05c607ca2cbc8190f2908262e782088b1b0a3441482768b0b0bfc2e982328adb2a5422b81248ad306d43e84469853e152c23485a10b7515662a287e680db02fc54d829f0422145c04f859d08c20bc442f806d080607da176c2af05d9100e097804b02550e4e1c988d1080622e22a4c39311a20fec2038aa08a87069413a452199721764246451d8fa62222278c829128e2a5a276c5a70ada288a275c8e70ab105ae0b5855c8807100c55044e18b3a1382036ca9b012e01b412244e1871e0ff21b4c62706d1136600b869285e70bcc27283d28997237442088948923192c6e98dde891f07cc19c8916802f118404f82f7002d0c461708310812b04b404a812a88eb11d448e448d998224f2245c9131535118e168837888b311ec35e444194aa232c517442985260a8455643898e161c6c43e8a96867717442e784ea85f706a443e40cb952a115c3a840c79532169406385a508ee05e43ca8a9e818f033454e80c301822a54422878d08c62a5c29980c7019611dc33c82bd03e6000417d867f15420cec363861e86772a743c68845018629ec21484d907121c5c364833b0f8e1c74310441f9a2a34aa1fcc83f10aa2aba036c06d00f20fe21f3c88315410afe6658ccd0ed61dc4557405f80be0d820ebc827057d02b653b883c815302a405681d687cb152c194851c879b2a7c6e980dd0c990ee63cf8698876725645aa8956876333c4166426f916e0baa103c8b70b1a081a135c26b0902120c25c8a9284d72a7c1d88a99076609bc13586f08767218454b43b1952a02fc54943af90522a62173c58505cd0e361a785f685a70b5c16942bf90720afa0afc15f11d90b3e16784ed09e21fc21c2cccd1996347468f82550fee0f921bcc4230e0e14721a4c6dd0b2d0cf647288e7153a1aec18743378abe053612a814c866b150c27083d28667211411c82c315350b9e2cc8348852f06cc43441938c46181a0b6c98511c105361038a9b000622dc0fb413f830611c42e641118326063c54b87490c4a1402085c2a10a9e1162084c0ef01ce1bf201ac5df0a39004606480350021039646e85f6810b24043f84059850a178201cca93025a1102012c68f15362a7c3448a9308ee00940728a9511ba1a34061829f046e016401c8817010a19dc4708a98810b152c2bb85a50109039654f848b0b920694378405980b2229454f405b869e1a6202cc059004a203c34c4059931e264428440258072204c344868d0d1e2a5402c80250002123417d81f500b6169454d405b936207bc54d829f013e2a640b980b112fa135a012c039004a07bc02d8689152a04241f38a9e804b016409f805b004a2a4c1418689152a030c0d287750066008c31e8131026604440858617080a03942d28a9a81cb0394134885e827f1a3c34688170cee191c0f982250f361ffc2b441098b4a2a6a072c1a502122c642a480e48213069429084f90969039625a851e80b70164347868d102e0e4c1c7867711c22a6202cc02515260a0c3448a950072203c40180c30a6611dc33f848900b60e4419b813f066a0ec40e2855b025a01640f9405b81861a2454a803900b609940728783075d039654a8a930a6611dc244833d03ee04244498ac7153d016e01284770ec90166019863c804b039423b85330d122a545498039101e200c0618817052e039423b8533070a1a241998a9515260a0c1978039101e200c061881704ca053402c813f02da0e4c1c8802500b60ec4173416d95260a0c3448a9501ca14cc23b8039018609a40a68489034a0de454d8a930b4a0b8c3c181f3067a05b214bc28b052e0e341d94297952a0ecc2448a9305062a541978391066e00941c8839315262a5409f8335087a0ec4265829700b50ece24481ef075e221430943af8b4a2a6a19bc2e5075e013a19aca9305cf1e6439e812d08f9016e24481ef038a0f3420f87f8804b0ecc1dc80250ab607ca02cc48915262a5457f82e505ce071419e80950c7a0424210802500b20cd402d833682db009431e414d88ee12240f789b10b4a2a6a072c5330d122a54347868d101e205c0d286770c6a03943448a9515260c7c54f40e582da0004072852504d22a6451c814d10ea19420b6c64703e606944078689152a205c346868f0cee00e4112848f0ffe142436c8569106e05b4248829b03de18dc512465182fa2162323ca9300fe2a6a31bc38f0c2518d62a58a9e8c130e3c51243338d122a541c58457112600e44078817129a1824549894d0d1e1a343448a9508ae0ccc198838b0072203c40b86770db2207c2b483790f3619e2304c53308ee222c30481c48ad308642b4403981862a4c141872d0071185621a804e838b12240e246098b4e1ab227cc4650b750b5616a804e86cb14cc1b244c183e6172c47943858d122a4c54d89a9153d095e27c825707090b7616e84c08c0b269c74e43a588ee0e92301ca95053e23fa2fbca5510422d2451145f58e4a17b2117c22f081238fa2f7c4850de517563c68a988b9b1c4c35b41c583ee12ec0e24597952e1aec2f74595836e2a5a2bbc5330911013e549833d009e07da2bac87f073115ce1cc85a88ad3238454c41e9952e05940f487a08ab3194432f85e68aaf0bf431b416b85c205aa29fc7ad0f922a5a156c2fd055914e600e80191082234447583f68a5b066c0ca81350d72))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6206ac1710a4e1f541dd85d70126087c10e40c7812e16942a582fd08ee0dac2ab83350652114c06a832908ee152c2ab863507ca2a741c486370ba20bec31b85bd0b8617442d284770f2a05f40bd8453065226342a5863507ca2a741c48757012e0bf419a83a312d201dc03c84130c7a2a5c1028a930746031c14486430c390bee17d85a50dbe2a84229809710760c941cf88cb05d21cd42278a9885f707cc17d8a9709c62a6206aca950fca191c54a8453081604e41ff80d50579191e32387fb018e2a4a323c691155a16f4293464384560b1231ec4e3153118de22983290b4a05ec4c684770f2a05f42a5863507ca2a741c487570dbe2a8404b822905fa108c54b87490eba1d64439849d11a2259c2238a3b15310f9619482fd08ee15e42a585cf01b21f541f284a5064a1f5a31ac453012e11dc17e85a500e60ffc31b85cf0c6918de2a5832908ee155c04b845305fa169403983ff057a0bec54b8a9d10c22a6231ac14b07c9035654a80d50fd1189e06c87d68c4322fc3cb842e8c370d0c54c44ff952a152c17e832d09fd16ee142871f0852117c2dd461784d61a243018a928a53172423f852882ff12140bf42978b9e0a5a170c2e1127a186c42883108be338345508e9d0ce91786678852b1a1219822dcc0851121168649e87a30485166e33087a3092d165622284970cd915ee550838b0d9d15e62a583d282ef0df40b4817701b90f9e3d4834107cd080e54b89ed040513de17e846109ed0ece4ab83b3108222522b4c5b90e9113e627c87d289ef2a7c2ef84f703e5024e14c824b012609121f0c90b07c11196188866085db119417642038c46080a160c0550581090e121893d0c36214447b455d837a330430d8521194e23da2adca97194a17644c14551885e22fc2ec8ca68983190c26044e189d613e432287d309c106ae0de81aa8a9337dc3a545479bee23d2021cdf70085150e6fa88f485930b242cd44919022124229fc8111bc114e63de84908a6b1ef46f0452b9a522472163c2c719fd14761638d0080170b1c005427f84fe33fa27cc27f1a0113ae13f800a898f14fc2a844978a7e1572217c53f19f90b86170854684db0b8413642438486151a1d8c53505a2149a179c9ed05e50bbe2e7814b085d06b60d683b0802b005417741a3834616821e3c6810a550b360d682cc877b23742a44209865208221c9c8dd07250e3e34184ea82bb0e2c0ae42e7871e0b9a18ec3bd15250aa615484f8830b290c1e34011863a004209fc185027d116646e85388317061c0c54349832215a208bcaa10eee045c42581f485e71b743528877148e267a0b7c89711b605ba101ca9710520d220f8c4c7153a07c438582e104da09fc6998c210406131c53b8a9c8407138c17984590406125a0f8c4c71a66329c147827f001633c467f86450c9e22243e982e103e1130632284c0892f193c24b88888a2f0a0c2a143218bc234d41908d010c9e22243e944e19112193a263c531153e0c6c23b854b0fa9130628e864e892f34043e9420788c2123a0dec24304d905ee0bd81bc8037095400d877d040d1166005864519e233fa225c27f0643002c680864485e72a54619813503550b6e23b82f2842f31243618c46842b17c454b41cd952e2a8451b81cc84271c2c38d86f1152d07b65508a3b09ba0dba0cbc6ef0b29021604286891529063654b8161032e156c0f687a083131b142604085810a2a7a0aec43508b102163448a9b010a030c0ae8a930d1a1a3c46e834f03121a3c346834f010a200454c418995422a6416d8a77094220bc10982150d2603cc10b415d81860214347868d152605743c68a9882bb0d3c53b815d10820e3c5178aa114762a620aec15d1542200454c415d80da2a6c04f859d08c229dc00b82db02ba15ec24b80f3098e2a620aec461095e138416d8a77002e027c2ce8a9902ba005c190869282bb05742634085810a2a4a07aca9500aa24ca042c18d08962a640428a5515361a2454a809f142e280c2d380c30a12000454f84af01ea06241f982fc81eb027c2708aa112ce21b417e844707ea24ec07a418994aa0ea42bc8a9b1422169c245815d152e01bc05580a10781057604f86c502ba0622037ca9b013e184c03744d98eaa1d4c02b8332898f2a5c54a80ab00de08e41e080a10d15123e54d8a95013e0a7c245868a831b1a240c68a9488972a6c54c80850d122a5452a8a11018614240008693153e0c8610884d9042f014454b8333015506362308a9e810b021454b836d1531062618f848e810b00bc23f8533010a221c29340858d120894061861703520ce454d8a1903122d7c0c6832102ce14cc23f802f0c42085c2bf8a990b060acc54d821714aa2a5416d809908fe285c50185a70c4e0ba42638a95013e2a7c28b846106b2265c2258123055e0212313c4670ce5021627a80848c4308942ef8a9e8c2f11fc01786f1153d184e54d829f009a0912306c8310c19181e25686ec8b632a5405f829f046d0efe54a80bf095d062e0c683bf03150dbe54b87490e1620a415b81f90c4a0dbc28081670a6a130a1b8c5eb166616c2198c5350a6222ca137c55f0fd61c8413742ef95261b841b842d788ee0cc416b82ee894300bc25043e18b920f822b2c8f91ba6159226cc31f09b1123e230848e88ab06ec22a45e184fe0b8413645cd8b961bc2273c20b16be) (ReplayFast.packedGroup 6 0xbf404b80c7004e00d454e868908b229dc01f83890aaa2a6201fca770d120cbc05683e6806b009c06380970b4a0bf423b84d7006a024c55089670d1211dc2a5845914ee167c3ea8533152e218454c403580c236f40638ebd003216940bd8cb90016152c17e847706d615e42ab82db09ae3a7469a803f1862157428e8645060e01c4299852f09522a5c6528e8b0bb223dc45f8571111214e4033882f03de00d403c8ee51c96025c316801907b2174c2e28a931842021c09e809b04a202e46e28cf1049614fc3e18d090fba182c18189890a86020201ac0350fae01fc5494035806a01fc549406780c236f469a85a502f632e4005803f1862157428e8645060e01c42998a970bb2329447b88bf0ae2222429c8e0d0836031c17e84770af212a474584a51c963af4316854b0aae0f6454980670a96024403b40679dca308404d80671b8a174c29f8dd31bb615242f8856505563422033cdbd0c5a1ce404d8dc50a7e019c67887c281330cb422a40938d12025c00c82fd0b4a07bc46f845914ee176a040ce1904e501e610884a080ef177c1f0407180c2169401f8c31004e031c17e84770af2152c2ab87950faa177c54985a5012e11640fe87d5065e05ec65c855d0a3a34d46de8ebd0c5a13a40be8a99012201fc7728aa11c1a259c3088a790de6149454b8ca50fb617643bb88f7117e15c44448c2101363714038853f1b7a34d42d2817b197218b404d8dc50016157428e8645060e23dc45f8571111214e420d8e4b0e72019c1558d0880e306bc36e89ed0ed9019e6de860b0ac2385c2a482d880c311dc2a5831b082900fe2a584770aae118454980bf053e025c096812b00a234d4678803f0bea2a8406389671c1a16940bd8cb9058e1eac2ad84c10fa6222400c82db1532094467d8a970bb23294188846b111a124420d82fd077a0aa40138e4b1d7a1ce419a8dbd1b8a14fc0338d35152633c42d2817b19720b1c05f829f007e1eac2ad87d3111200642a582db04a233ec54b85d9194a0c44235888d1b7a371429f84770aae118404b812d025601442fa8e0d0982124420d82fd018e392c2bc84d707b214bc25284a900c20c9c2858507061101866de8aa10bb2383404b82fd0b4a152c154829f1d7a1ce400c857900e202440408ee5048a3a2c74e811900c101c67458dbd0bb22a84706829f012e0bf42d2854b05523af439c80190af23a741f08ee5048a0464038806080cf1f5419785df069a18440488dd31bce29e47728ddb081a09dc1d586e70b1a24d414287db08260adc70b82ad039a0b62030cd0902ee1984206855f0c16385c33a8a7905b100fe2d2817b1972002c16386450032152c16d8251018e392c75e873905fa11dc2bc85570f2a0f6474e8223041e0844684821b0bbe3b9420f8aa11c1a1f5444485310a6612a41858dbd152e32942ad8e8b0a7217641888cfb083611ac330888d0abe3714305853f0ac2385c2a482d90ba619d2013c0270b622a4a013c54b08ee155c01385df03fa0c6c6de832d0b4a05ec65c800b1866157428e8645037a2a5423080c71c963af4316879507b22a74699830714ee019c061868f00c22a4c6108449044e08ac04980810e2218841a68d0909f2347404c8aa11c1a374c6f38d1111120ce4456864d111a3b944c4840d1b8a376c49a8a990be200fc10540679526009c1978a95018e024c550896714ee0eca01fc6771d15009e54a8461004e0abc030854b152a009c2d282ed08d22a7453d803f00ce2a4a030c0c30ff22a4a01fca95004e11a46998c33037a16940bd8cb90aba13e444484e11a12025c063846105fa152c17685c1077a2a7453d82af1d7a18b439c84770aae101c03b8079082e056427f8d1d048a01940f98e0d0a962a741c48d33152a118461982fd1526308438886211a222234248841b153200045508ee5153a2074105830f194e00fc5508a3b1c1a34cc6198e4b07ba259c71184470ca6374c4cd895f1d1633c42ca403f87e6243c2ed40278b4a2a5423080c7012e00642a582fd08ee0dac2ab82db066a009c0308073080e01dc2058079082e104c34882cb0a4e1f540ab81550b6e2a741c480d5152603fc07c80c30a3602ec08d82450002152c55082fd12ce2a4c55088d1153a0e244ab8381153208741878a3b04422a5c22382a7007e0e1a06ac1230242030c11c861a80c3152c23b80d5012e2a5417e80270a9611dc1b585330d222a5c09c8a930b622a7454c882900c22a7454a84611666030c0928239015501860308a9c81ab0b2c3ea8a9300cf152c2d28a9d018e025c54a846105fa0ffc42082ad08ee155c3ca812d1532024c55084ff0672207451d8905121e259c2ff895b08ce030c033863e81272a540968461012e152c23b85570b4a1e54417821b0a36019e113812480c329dc4484027952a118406380970b4a0bf423b85790a96155c3fd813704960a64090802700c22a5423087fb026e025c14c8121004e031c0b885a505fa11dc2bc854b0aae101c06a88410672019c0f980e301262a8411484770a66128c2548a9914762a4c4b085b106de2a72049c5270faa0eec2eb8093043e087206ac4770a96101c550809705fa11842d283f3118e105c2ab80d505f20ba42278a9881ab146c5494061855a0ffc05c88410672018423385ed03e62a8407180d50a66128c25489670dea2a4c2d88a9d03da)) (q (ReplayFast.packedGroup 6 0x2a84002880f008e139a002c03b090a00b410980251542234454c826b000629dc3d489c10b3a28ec02e81b903760694131857f152e16045498861152a001404f806f05a2108402288d90faa036c348405d8076121402e802d004e0094550803b090a234453b87a9000610fc54c89c10b3a28ec10980050da61e2c3c4828080bb1bcc54b4005905209ac54a8461013e0a7c42f811f006e108411f824500ae01d426c874d03ee1d7440380050fa2183c3a4402d804a2a8401d848511a209ac2a981b301ea06dc0168689152e1ea4299894880772a640128aa1041611fc2ce8a3b04d6000c53b878d00ba1104549803b10c22a5c0d2894a80772a5401d85b108c2027c14f801700da217c0fb804507520bc43eb83f50dd21794207880b0b75011e0428002804b2a64135800300f229dc3c680470d121a34347802515262a541a7805b152e00ec04f829f06da10842b98066808f000c54c878d00f2139c53b882f04d6011c54a8461013e0a7c08f80370842015c028807100e612144c8834f073207f4549869f0fae17b42d885e502be11cc07881f705ca1bf2039c26b008e2a54230829f013e047c02b805100062a6403c8037084201c43c6869900ce2a643c68047152a118414f826b013e047c0288a770b5221c403f8a9280e304fc54b8a93034a01fc2e6406788c2184c42f888300ea0f42023c04700fe2a4a023ca990f1a01e4417826b00061f5c03385df03e600fc02388611531011e54b85330bde1a642ac8765086e153c02382831525011e13e8293008e037c0388a92808f2a5c0fd878d14ee09ac1cc857315260d04391828b0eea059424d849f020e0d6c1aa8315008d01c60b3872280cf2a64430800f105e1f5c2e68a9680bb1e3453b88d109ce02143d4403b952a11841df4027804e08245494027807601741948aa111a2000c0138a99152e069453b89c1110e14a202ec03b152e0f3c549403d849e13ec3a2403b9526173c19480cd08ee009c28f814b037606e43ea85450a9e017421c803d154223440018a991476019c0008a950076032a000c36d154228ec08b815308ce0004313406783fa19543eb805f85be0c9202ec02708ee0ca42e780cd05de11e2023c76903ed00f61048a9280772a844688453013e2a6454981310f1e03ac2c980d903e60bdc19283ff05d211ba01ac28d105210ea016c1970e01009e2e7832907da052c2a582fd0b4a2c5c2298329007a0d9c01385a50a960bf458b839505ae0c9455082e9094a234426f817303ee025c54c8963089d009e3eb809d01b20ffc0398115097607dc0b984de80070bf42a584770af2009c25d8035000600ec0168453007900ee54a84610096027c1b4402d9526000c17e84770af2009c25d854b005a2a84468803d0b4a05ec65c84611862157428e854b08ee0bf419a836b006a11342dd845f07e200b455089671c1a392c00184d7004e037416d82010af212ec005855707b23a7475e80610faa36f4299852f094a12a43488ca5049a10a474588f7117e0174485853d1dca0f6c1f58e37007609ac0618d350f76271a01dc2fd08ee15e401a80030a960fc43ea84a50b4a135c16d8557004e12ec19a836b089a16ec22f86910a5e10a402e853d07d204f43ca803b05fa11dc2bc80350006152c1f8802d0faa12942d284d705b6155c01384bb066a0dac22685bb08be1a44297842900ba14f41ed8e3707d6242c772817b19721184618855d040214cc65288f7117e12a4745824d00c236f475e851d1c1a392c06e800b07b23a74577804714ee34d46e98290808f383472585db0d12374c69a82908077011c11182c50076017a02ec3f1097200fc39581f3013a011c57786e70c2e29dc1a04047906a09ec30b85da807f06ec023402d800600d417e84770af2009c25d854b0aae20bc03f84b90fae011c2f64003806a11dc2d282fd09ae009c06e854b05b608042bc84bb02f632e40058557066a0cbc18d8327065a177c1948dbd0e560274725806700ba30c42ae851d0c8a000c226845f1ba62a4c610814100fe12e413083630c422a84706803f0ae2259c69a8ebd0c92184444483cd14f222b420d86f30dce1034652809b1a123714155860b11fa385c718865d00ee3b94427857e8007152c23b8557006a177c00180c51525000e2d2817b1972002c17e854b08ee155c2bc8027097600d419383290636177c04e832d0e560174618855d0a3a19140de80671c9636f419784d701ba0b6c10087950006089c68484f91a3a1924549814100fe09845508e0d007e259c69a8ebd0c22222453c85390de6106c65288f7117e34444468dc50a7e103461082ab0c16385c718865d005a027419c88bb140e01c2016cee500ee33c4164400385fa152c23b85570af2009c25d8035064e177c04e806706d60cd454985a505fa000c194809d064e0cb4395832f0a9601fc1308aa1007e259c3d5861114f209dc1d5828d0b762a643ed82b706f6051451d849d068a0d7c45582ad005a04ec08040778c523914318856e80e31cd4455405d88c2012c14f80d1025601741af4067952a118414f80d1006d00d617e84770af2009c25d854b0aae00d454a8461007a2a541938999152500d62d28a9d0a9611dc2ab82fd14ee1a2401a832f0bbe11ec05681fd013a0f9c47286c90aaa2a6201aca9d0d1229dc2a583890aaa2a62013c5a50a96) (ReplayFast.packedGroup 6 0x8de25d876f03ed08c62e982948447154c0d9822284570bc41c940d3805e252a012c0d3004906ae13f81aa844f152c43e42238bbe10da110c6c503e5058e189886502c605cc42d413d827a1f0a10eccb90439087e37d892284371ce410d421d952e32942ec846484371264100406784da019a10cc8e50c3108560d0858484172a74106829c833b009c0ce8a9a840b1a0c429420392ea25720f6c18d111907ae0f582e081ef12b407b4149829208c4360419d953a08444404037952a030401b402788ee07b454b8071153e080c0ce85330aa6121c2da802684072a6c4d48a9e83e729ec37841ed90c22a7c54d878d14ee20a41248a9500aa118404f884683d71e8c246418b84861e8c0c541e98472065a0f3c1a105fd07860eb83d883a73a3c0e941df861a19aa0ebc4b10cd5074e2588ea6839b38c472241b79c5e196a0d7ce2f1c8906ae27586448017002c32241a99dca19ba0d3cee508490686772863a833725540f089568307119c2f34125824a2a8200ac1830405004e009801480b316fc02c419786e22a7201fc32d007d063e2d182ec80eb14ec03a418d831a131a008c793071d00360068010827f1a3c09f40dd81ba2a7a0c6c2e1085d04066198ca504862a5c61088b10201062e0d5893c82ef106c32c41098d12030c11b40f98a12077a054c0a9048101c60388a9b000a2a7a02cc52f0b12110c02c409588c2015404a40b984320b9a04ec38b08f61dfa038c071153603e454f407194ee01c404e870b09c5027654d8a9313522a7a038ca9f15261e3454d80b90d1229dc54b809d02122a844c28a3902ce01c205cca9b152626a454f409d813a218454d8a9313522a7a04eca97033a05dc0c58aa1152e067454d854d0f1a2a4c05c887d013a1a245508071153d02e65498a9b13522a7a04ec689152e14cc23b8841161a0e4434f809d153e0ab419685ed012e0632038ca97033a02e403885a502e2251439b407188ee169417a84e500e1062e54b819d06ca1e3401784e6830b002c3228cf1058d047e0aa82ea821314cc344878d09ce00bc23f811f02122a7a0becc210e21050e537814282f71a4c250417794f60d9200fc2c1152900764ba896512b1006600f801d00322a4c060861482e3025c20383f682cf210430441599a2210bc09b88be82af1e340eb41559a3e0d2468e40218042007c0364151831e06441584145833606d4158414392d6061209ec62d108504ee2af8931092d04e63f785f8826f1334175412d98420c44549866104dd04ae230839b0681049632a88cd0c01048652a886a823f140c23f83d6823b11ac2f0411b8aca385a08accc10b41036e68480da814b02940fb41098652097a081c9350a8d031e55088cb018d0406080842f1a2103764af80dc8203223400d85e0808f371402340db917e036a07fc8bf08d503e62d2817a808f14fc02340f5930a050a078c4191d7a14da077c14d1179039e2dc8a9c81c7225c436818a80d321b403440dd881a1d1c2a440db9a221782015c8c7068900a60dd8a9d005600a40378a7701b603742f58333153d03760dd8a9d0f1a2a6206dc1bb153a06a454b8829153103562d68e231c550346009800f03421732063c9c5154102ee11c824481732a5c29981e8815b2a7c2a584f6813b0cbc1f8842712a9026e6e2853481270fd458783fa81232a5c414891a810f157c00d82aa8103371c2b04077892e1984316832a80eb07fc4d64073953a09ec577827680e3153443c406f834e079c54b406d81ba2a7a033c2e10a42329a031c2fd0b4a1184447405d99721572023c5491ba6376a01bca9508b612ba013c6890159001600180050ba617240138aa111a2270454c402d952a027c01b4027800a09a4132826b004e009401685f5152500ee0838593007900b6001802d000a1724577825d04d2009c54a809f04ca09ac161804b1532139c241815f03de10842e98047000a2bbc1348027152a118404f826b005a120c0af85d300062a4c30182f100760e4c34f403b800a2bbc134848302be09ac0138a95013e17241328a990e162a4c30182e5084204c40228003075e16fc2e285d300c605b408e803b02ce01ec10a88590ec2164c3f886910a8a13cc4e5403b8b4a00ec1224047952e14cc0b081d115262a5404f8603008e03bc07382e507aa1a7a023ca95013e180c17281088077130c26281510d2100b63c68a98804f009c002826915de09ac016803b000a174c54c878d0d121b4a01dca9705c500b62fa8a92804f2a645498003000a174c2e4802d02da1e3434f826b065a00fc12e8aef10c22a5c2998033014e011c135832d007e009c002886115de2a5c299825d152600cc05381ef03a600b42e986890bb61dd413482650b7e17140438799010e025c4308a97108a1e34135843d00761f5424285a9048a01d4081404783ee0b942a0403b812e015c168854506b6237c2c98aad03d6092c0be8246805b000c00285d3152607ec1cc88e511ce1e343448861118a037c54b84f102ce14cc3e5400584d6000c54c80050d0a083457a820f0422096c13385df09ce29dc55085ed03f600fc012868910c22a5c29985ef0d3210dc379802d11ce23941cc88c501be13c44c58a92805b21843448a7704d616a41a08a93152e1dd4019872306b60d54053849b093e220c0f780970839009654a80510585001654c8003004a))) (q (q (ReplayFast.packedGroup 6 0x46c54b8ca5051e148465c851d0fa6222422583070a7234247258e8b0bb2388c0ad8e0d029a392c6de8d09153e001469a811b194a0a3c0068a970a42112c1838cb90a3a1f4c44485391ba622b40ad8e0d00063a2c2ec836d1476388c08b82b1081a0a2c2228311043a03fc3a0811f1c5606bc404808f1b7a11fc2ce8e8b153e001469a811b194a0a3c0068a970a42112c1838cb90a3a1f4c44485391c4634246e988ad02b63834158840d051611142ec8311043a03fc077859d0422342469a800d1972006c2af80bf053e027c230848b04aa0f141a5840303ee06ec19c850481df020447e8e2b0b5606bc46180f0811f079c3e0808f1c6e12642d5896101dd053654a8c33026a23dc07f86610e82011c08f828b1c5611140d7880902aa079c610814c822f28ec32b8011022d03c654f8dd31c463a2c15888fd0b56023c0e981e107b20bf414981b70b0a03c475881630521056e54f809882ab2a5401280bf053e1ecc00b834b0f9a03a445d412d825a2a7a09bce230812143a096ca9b0ba62a8404c40d5905e01fc3eb80d4823f247c0c5808082370a0c0d286f301a209d424084b881ab2a5405f8025061102e61f6819904f1026623b882f00fe169417e87d711d211e410681790fc2129c42d4071905e026405c400d953e0a5c54f80d50ba62a6c00680711541035654d8027033e2a7a038c19d11a2000c4d480950f2204ea007c73101aa0732006c00d1536000c54f400d801e2a6c03f800d153d006e61888f718422a54096873f003604dc2af400d8366154c31c800d0b95003e6de800f153d0156468892a80a7295443586ed069d003e02a8a9b152a01fc4178053001e08340ba8189152e01c447388e502a501c654d819d00aa2a5414b8027033e174c036807f00a605d4417820d001e062454b8d35186232940d980590b8a120c0ad8dd30812388c6848cf104861bdc0de816f060e09fc3e988890a7222b413d82250276383c2ec815f1842046c446811f00e1046e652802715360a5c725805518622a540ce8d350e82011c1338809060a046c74584b309dd046e2048e23014a046c3e08155043d046e204811b036a05fa09dc0950f260a02036c6410d0e06aa029ca9b00aa2a540d9807f105e177c2f684b900a61dd454b806d11ce23940a9406d953601fc2f681fb004e067c2e9829700aa2a540ce806d1c1e259c04a8611112e12b2036c027153606cc41784b900fe17b402985df0eea01640cf85c5007e154c1b0813b00da0dd4128413b83f606c40208c21152e0db402a8a95004e2a6c0cf85d30812374c15c83f1068204ec0ce8a9706da015454a8297004e2a6c0cf85d3035634d468481b319e230c465282430dee22340de827f0fa62224023826700b222b42e2816f060e14e4711827b1c96202418285db0fbe1dec1a7878102363a2c3508773051a1e7209dc8970ef5046e71182430dee2234023874104ce202405287c11c56247c08d8021027506ae46e86410d060e320cfc5530366067a0c6c7c1014905fe2048e23037a06ac183827f04861f4c444853913a2111445686fb05d610340c68267111a20243a0817e833f1ed421b8199841a083c2ef417f936a02920accc310486056454a413798622a543308137033d02960e983d903bd025646889be80ab02fc152819d004e0a640f78a9703321eac2e9805501ca2a6c106820f153e177c0bf4055953e02fc01382a503de2a5c3d5855300aa0c7c04a84611536027c3958403047a02920f7ca9f153607bc14c836d033a237403f815d135225e410580e5131e1dec2ed420b817e06cc01385d30416088a0aec5cf02b907be54d8a9f00c505a605f87ab041a03ca036c8b7049a09440f784f305ca0bc41bb8314807705a43ee803b00d90a6623b8a9b0bba2a7a0ebc79311c6289a0d6c2930359069e46081d7034d08567158705088a1f0418b81e783a6079a0efc1df034f0a4c0d3821483cf0f640ef81a90526079a10dccf115321f0410d814c80170b1c00542858a3a002a08ac1150a3903fe07f85e0801325dc004416f99e206aa012c29f004903de0b780f684fb0bdc395427b84fa0a143a0837d02d2093444640818102046a021c27b10ce010a0a6ce230f82023c71b8e39093216ac494814d04d5007e54a809f003e24dc16142958536024a136c7f313b617e20f5c515164e0aea0d6c1b70e66161475880f0831700840a2833680e30c040c580db035a34d40388cb8837f0b343e18dc7037d019e13681eb00cd045602e81bd0229069e75a81a685273ad44d142919d1e18ca0d4cebd035106de75e83c88087010c0db428b883606da142c9890ca509f6021865284f7010c32c4277917e15c207dc0fb152509ae2be8a9e823b09ac08e41d183a22a5a0cfc59b02d5061e106819e802b061c00a4273846213b2135c18b0aa109a63ad875f0ad1062e0c58066843329dc10c41d18a6612fc0e84025804a2a52133ce2308121c12131c263144509962a58388831f153c0c7426396ba28a2130c4770de5097e1ac835b0a4509762068047004205143b380da845f169419685df02f2165a082c7c1020a08ba12dc39d039d093e1c2855e83db157c1c282aa823b04742ec8385194e07b2125ce2308121c3a124c069095908be314822e848f102439842458d922432086c53b0986132408684f503ed090617e859909bd) (ReplayFast.packedGroup 6 0x1cc54d80791862018a03cc01d01320d3c00d85db184225d44c784ad132628d40068a3112f60f7c15f8dd3002a1a7c008848500b234d47458a9b0812388c6de8e4b1972017408a8285060e01e46528533023617143e988890a7222b44e88445008210341338809014a1f04715891f0e82036c1b18c49188e18b40a381c480f3006c2ed8dd31b7a25ec4ba800d0132263c2568993146a28c415f805d19720d3c00880151d16392c67884091c460a14183811511ee09dc444853913a2111407f80470e82099c40480a50f8238ac040813d123d01ce54b8ca7051e123427084f9111214e418884091c46274422288ad01b609743a08267101202943e08e2b123e210c04b84070559010618c82b11086260436b86e50fde101c2c982530e8a13f42fc403f98620a7c0b4401d80f22a6a00ac099153601fc00d800d017228e44c2803f0f1a0acc47085a502ce0e6400a8283034a01cc4c288e105660e6438c889911ce03d43c682190a12050c06488450c5e0f1c00e8157067e01041f7877103b101ce0538a9e807f02644c28a39153601fc00d8073007e2a5405f829f0f561a1410685a502ce035454f40a7952a02fc23080d5041a123a01fca9f153600fc54d8073105e006c04c80b900fe029c0fd81a2814f28e44c28841145a059c3c887930d5e26f201fc5a5153601cc417801b013202e4064898500fe05c4077882f0a6606941418a39044a1e442f684b9144a00cc01f872303a2029c0fb84bd0a2103be07781fb034503be4c28a390732264c51687930d5e26f206ac7f505ee03ca064c6dd13da0db43bb80c480e7026405c8a9b00fe006c54b86dd13da0db406281fb0eee1c343118a95050e02fc14f8073041a17b454f40c5930a28e41cc8993145a1e4c25686af10de20ca05cc0791535026e4f687770e1a188c54a82870f65026604c8a9e8123024423a409980062a6a03bccb911ee05ac2968076812305643938918808707fc3d0401b953e006c54b823104c100d645a80428037006c54d8035032a06444f68091153608c454f809881232a8435a896710ee08ec33b82f300062a7a01ac01b16b228e401a86e3153608c454f8098811f08bc2284035803628e45ac8a9b13da00d454d8231153e026201ac03506da000c54f40538c4a2722015c967005500d655086b50926259c43b81c6803708c454d809b025a00d4118801b1536014c04780908137014c54b409180062a7a047ca3b14aa01a454f822d0b622a5414f80bf01221d644cb8057009611dc05c854b0b4a08dc03781e3056e26bc093858c8087024405f815e806b08c454d816f153600d40028a9e806b08c400d8a9b025a010c54d809b046204b454d801b14e229ac5ac86d7001a1d644b3836d153e046c0648231153604b400d8b59153e046c5388a6b1436287403c8e8b08fe0db44b38a9f006a0314061808f001a25d4077806f08f2152c12d81cf094e03c2047c95d133a0cbc32a84ab05d20e9c3eb83ec806b2a7c0068cb9194a0c4403c821106da1b5c01a896708e207f432a84ab05d2227444f83a701aa0ed201ac2110dce374c54f847f001a0db451d8d350dae152c047806f06f211e401a832d064e17a423388bb02f20e742538240811f1b9436b875912ce392c15b81eb011e27cc30289b90bf2134c3f9877b04060d5a064c15b0206031406180c90b9604e419784710caa12ac44e889f0be6152c1bc4139953e1ddc51d8967027205344ae835312ea169c077806f08f2152c17e88e902f208342fd84a709bd040e1b686d70eb2259c08184710caa12ac44e889f076a17cc1468150820700343bb8a3b12ce04e40a68353020628ec1a986d7051a218c0a984d31379040e13a806f03d626da04dc003153d010e54a80bf0a2e057c3938195032234d40068cb91866045402e8a9519e21f4c4448dbd017e145c65288f701fe026c19085391c463a2c7258a9f1ba6056c2d884610e82383442183bf0206010c48f85b3042905be54b8a7702c7046c54f415f853e08441e2858d00de0ada0a8c06f04e905364b3877702721d6436b86e504da28ec256858f0f4a21b426985f9088e1c544eb89a503ca2abc1fc83b70c1a1a6c34a895c82731d6436b86e504da0db44c7834f0ef608144ae86a30d4e25d43a789f3134204e455740f182f20902077c7590dae1b9413682b703d627cc1ab40d58fae00d2047cdbd0e4e329414785211972147413b8889115a0a14183853900f238341088e2307b20adc0f58831006a16344f981bb03720a84286857f13a2160c2c0844519e21f7433480ff081a1d04382891f101238ac46087c10359006e54d801b152e014e02981a508ee07cc54f405382362a7a00dca9b0036001454f401b825a2a6c00d8967153e023c54d8a9f025a014c00d408f9c1a031c001801f8b5a3a2c72580691b7a34d400685d919722a7c08d8ca5051e148428e8c3311ee09dc4448a9519e203fc02381511ba61d0448f87311012112c183864d0136010c22281350eba18940478a95017e0a7c04f8421004a11fc10887b3078a0d2c2ce858d01d201bc19c823f0a021ac400f85df0761023e0f387c10c5223f461087c280d30db446389670302023c1b688c712ce0604376806902a5014e463896700f2000c06a836d0302014c047c7930491006e54d85d3025a2d646788dd31b7a2a7c0028d35001a)) (q (ReplayFast.packedGroup 6 0x2a4a013c71506621e82010c001004e2a7200ac0151535006e14983d8802f3084678826a802b000454e878d153e000400a8a9508fe2a74422802f0426187a00ac001153a005438d801701a62a7a00ac001153a29dc0008a9d002a006c04283428037000c54f4017802a000454e8a970e1620a43c68196802b000454e8239108a00fc54f8041008a00540008a9d14ee014c000804515422a7c23f88c700a200fa00ac0170b3a027c2308015132e1a4c02583c10176028400d83a9067212dc03e807b044a000454e859d0176006c1d083a91082211411c899700ae2d0c0108533044203442db856700b2000454e813f00a901663d080590992046412f80928043000454e8aa1152e20a401040599542259c35a887708e2113c4ab806b052a229a02acaa112ce000454e8055112e21b44ab810903ee0bc41fa8411089d015607c8a9c80a7000454e8045154200fc54b8829004101465508a9d005e02143d488870845011e6e980dc808b2a7c00a882f02f501062e0854f139900fe0018a9e806b0a340f44031953a1e3453b80b300b61a34411400994ea0022015c105026d009617f8231046500760008a9d004e32e46538c3111ee017454b8d330039008654e8a77153a1e340738094803b3424048401580022a7402880bd0665001e492800581020dcc48f400180022a7c0028a9a8003001c0008a9f08f6001c2e783ec8003001c54d801508f601042e780cd0a2e2a5c0dd814b153e08242298025154210e42188a3b11a200740008a950196008414f818f013e04c4075859301b21a443e285cb0a8a149a00ec1bb03fa19543eb85cb00bd00560208a9b000e173c0668517152e237452a8a9f0652011c138829f003a09d41e2882b002a001c0ae8046802b2a8451d8121012a1d0c4c7895304b200541b687770055005601b85b101da005437c8125120e0ad200eca9b008e0a7c54f800708b6033413883290b9e145c54b87db037600fc5508a3b008a084423f810b006a0d1c01886e70b1a00743c781110a8a199a022c0411536001c2e780cd0a2e2a5c3ed8a9f0652011c13881bb007e2a8402280370b62237451d829f14aa0db40298485002a199c2a5401586522a5c54d85cf002a007411682b703ee163439582bd05a5014e5508a970bee049c0eb8953129e163424a82b703ea04a400e4047800e2a7c54d85cf019a145c54b804106da2a543bb802b04122a82022ca9706da1ddc0158aa10412001a015c0e30055010654d8003153d00fe1918662804b0ca4177402195362a54010802504fa1fd201ec2cf09b615e40b989c28077027c0224007800e2a7c030402b8c0e07d200fcd0900ee2a6c65c824f04dd00760158aa0803714144964007800e2a6c0028a9e801b12ec23b83a506ba0f4a003c0071542007c4688a9b003a388c69a89671c1a006c6de8e4b001a32e454f8003012a1a143c887931a12061409d8471060e2a5461980cf026a0a7c02e81150f5633c43e98a97194a22242ec8c21020214e43e1804701020a2c71581cd10120c146e9821b014a3a2c0c986dd13da0312010ca95017e081c54a401f9536172400f800d0036001c550801d153611fc2e48a3b11a2259c11a8a9f000605541b680550502045c1978683040a19542ed86a70d2e1a8c255860103ba25ec44f889b04d20cfc2fe84630e9e07e200fc163152d007669a80071c1a2a8400d8dbd1c96003465c85ad118e2a7c6e9801d003e01b404a84d114762a546198685153634240c28e8b09ba04d405f81bd00ba16c414f8307108613e461087ab19e219344448a97194a040410e8741008e047c04381770e6223f422288090c52063200fc01b0b922a6c01e8a9b000e2a842e4801d0036259c7068a9700d200ec54a8035003e031a00eca9b00062a7a00aca970c4a1d7437f8014800f2a7c00e8007003600840368a9515360a7c03f809f105e133c056403d8a2e22d40618641152900ee04d80f680432a7c2e48070803b2a6c0018a9e802b014c54b40079536001c0028a9e800f001c54f4011997201dc0f64007800e2a6c54a8062800f2a7c04c8a9b00fe20bc3eb8007044a0db42ef8a97044d001e4178a9b00fe01cc01f8a9b00e6046c008801d1a6a001c00a8a9b00e601fc417839903f6068a00acdd31b7a003465c805d1a12006c04c813b1c1e329c47b80151d16008423a8cf10ded008671184091c960a1418381bd09f2222429c89d1088a23dc456825d04ce202405287c11c5634243a08081123e00840a289310ece308415540078b8a005402c8e8b01322a6c00d8dbd1c9608d43bb8399109a04ec5288a4b1c1e00f418c80070eb600ec1148040807b30846e984091c46003465c805d050a0c1c0de84f9111214e44e88445149629442d385d900b222b42068267101202943e08e2b123e1d0406d8363042e052435f83df080a00f42c381a702820bac424882504ae1c22039c01d1a6a2a6c54b8ca500e630c40314073802a3a2c7258409003602640068777073204ec7078e231b7a32e414785d9091a0a1418384f9111214e44e8844511ee036c0238267101202943e08e2b1ba634246de8741023e33c4330401180221ddc54b8a9b00fe07ec2f681868023026400e898f0ef6005469a8e8b1536006c6de8e4b001a32e41a78399095a004409d85db0682264c707897b12ea28d45188dd3057e) (q (ReplayFast.packedGroup 6 0x2a7c550882f004232e403380011a661e346788a7700a2342437b801515262a6454d8a770f1a00b401a8cf1004232e46108067153e2a8468486f7025600046998e0f01861a242578a95186604d4026816b008614ac128855f1ba6001a00ac02f0bc62a5c65387b9002a0c4423a801e802b2a4c54c8a77005a00545288a9b0f1a16a401a8cf1004232e46108067153e2a844178d090dee014451a8a31025600046998e0f1052209c3db87af152e329c18c80df1a3e004c188891f111a00ec0618689095e2a546198023026a0e440df84cd07f900ee2388a7703360afc330855f1ba6001a016ca9319e2008465c8a991842019c54f8aa1105e342437b8a9b14ee1e3402880011a66383c4c8898f007a142401785e3152e329c14687b908ea007c07086c908e22a54011802d0112020c1c8876300ca0ccc07d862a803f2a6453b802f152e004c2ed8ca70f1a00042f18d09184234cc6788e0f03fa234c01186ab1862374c00f800680472a4c0008d33153e2a54619813501e600440b0803b0045015e54f8003153500ae015801a8043008454c4055808e003a00ac015109900de00a803680a700540b64033802a00ca028c993002b005454c404f82fa2a4a025c04b001f003c1238aa08097202400d40239b7a020200dce8b03a6078400d8022804f00046998307004e36f201ec001153a008465c8a9306221c44653870b007901260098e4a808b383c550840902ed010e178822b0b52220a008c02100222a4a00fca930042007a018c001002a00c2012c78d002a139a011c025004606a2020c11d153100fe0228a9c807b000433d403b816e2a4a00ec01d152500de4c883b8806b00540724033931e11b2017c001104500160028a9e800f001c54f402d80020d0a013c1f115250096013802480030004549400b99e22a640108cb9001500a66788a99004232e416340278342008e54c8015802a2a4a00cc0191529003600680230f1a2a62011c041153900364a9894d153200540208a9d0d12009c54d8a950052253454c8953002a004c54b8041153a1a240558027086a08e454d8a950e16030c0188457013e10ac011856d0d9a0032014c063153d009e0208a99153a2a6c55089c100062a7a011ca95063a00d44164019825e02d2009c01300822a72009ca9f14ee004c54a868900962a64020855504c9004e0118a9b0026225454f40139532009c3c680190026245446a4023804e006454c8a9b14ee008c40a8485138210b42d783a3011e2a7a013ca93002a2a6200cca9300962a8421a80190b8e0e5c35e401995420e2c54d803315321e3453b80230026006448a826280332a84549804b005229dc21a8a9b153201043c6802d004e020c23b8019018214cc54f831f005d00ce5508063153d00be24482d508f900b654980c1025e20342f18689006e2a7a014c0c10b8611743bf402795260304550843515321cf4099813108ee006454d80230096115c3bf85bd004e14cc1f18489038a0f0c394814f03860f2a013c78d14ee28e401e8a9e8047008c3c68a9880472a4c01380c10026072c4a688410146012c46888e515421b2421a86bd0b9e0cec022823909aa2a6c0118a98804f2a5401380410089009e3c68a988027004c3c68a988027004c54a8689108a29dc365804b044e2a7a009ca9b0026115c54980c100a229dc54c80410f1a009c014802d14ee1a3447381830cfa1f8a016c02d144a2394122402d8f1a29dc54980c108ae00a42c8834f00062a7a014c239108a00b2013ca990082008c0288a990f1a29dc009899300a62a7a011c78d013e115c54980c114ee210446888e511ba239c4a68045067a2a8436480d7086a23bc486823900462a4c04f80c10ada04c401d8457013a16f42e185a50092220c04680b1080a041c25a80270a26158c1a88a9e804f022c0544023809e08ac54f40139536004c51d8a9880272a4c02a858b14ee2a840ae85d500460a342f18689002600dc54f401395262a842ea8a7702ba0a342f1894d0d12254449c82890182115c04e85bd0b862a641c58435013e15ec0b28013015607240e082390ada03a43bc8a9f0f7e10cc174840508de009c2a2837f00e9004e5498aa1086a15ec0b285d514ee057414685e3129a1a2414480c108ae02742de85c315320e2c299802915422a4c54c828d051210d42bd801315260c7c54f401382ca175453b815d0bc62534347868d0d122b040608457013a16f42e1838b0e7614cc04f801304722a7c2b6800301d21de41a787bf05d209cc237808d021a14640ea401382ca2a4c2ea8a7702ba178c34784350a66027c2f5802f00de1c5c2b9803f0f4202342e5810f002500a61518123047203a43bc85eb0f7e0ba4037804308dd008e5498aa102ba162c02a8a990182115c04e85bd0b8610d4299809f009622842bd816500ae00a40198775004603f40ed811303fe02342c987c480af2a842c58a93086a0304450857b02ca0b742de85c307161cec299845714ee015c04186c50b9600fc1d6810d0156218427d82390f89015e2c58a93154210d406088a10af605942de85c3071614cc3df873d080204c41e1405594722a6201ec993070628a424285a70079014e0018a9a80a32a4c00a8a9880970ca454f404594ee21142c8857480832a640008a92807f2a5c29981650f4202bc1d6402f952e12142bb40218042) (ReplayFast.packedGroup 4 0x3153a000454c40039532001454f802500062a6a002ca99000a2a4c53b8e4b009200340178a96800b342453b80571532001c0298e8b000a2a8420480011a6600a40108cb91842019c3e988890016009c707801115322a6c5508a9f0012218454b80130d3a018a004ca93026a33c40108cb91532308403386f714ee1e3402b800700a228d451880531d1600140008d3300521f4c444800b004e383c5508c3302d614ac2488015006200dc0198009152e329c28480130bc6176c6e987af12e6011c68f82bf008a003c00b8445101218a401540159526002c54c8027000234cc6788029004232e461080670fa6222437b8135186605ac295849100ae29dc00380531d16001455084091c1e388c09b89d1088a008465c8c2100ce1bdc0008d3302d614ac00d80550495004654a8861152e007400984910d3a388c09b89d1008e11140254007953200043c68a9f007e2a5454d84ca800b2a4c54c8a9f154220bc0108c21000234cc3c68cf11c1e32e453b8007007e2a54619804f026a1184026801501861ffc00c836d152e329c54d80411a122a4c54f8461026a30840008d33045600441288081000a06fc6de8039040100565498a95026a30cc61080011a661e3401785e3152e329c684828d008200440118081010615ac6de40079532))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80400080060000040800010000000000008a0008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80400080060000040800010000000000008a0008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80400080060000040800010000000000008a0008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 101, 103, 107, 156, 175, 182, 205, 206, 219, 234, 243] 0x80400080060000040800010000000000008a0008000000010000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
