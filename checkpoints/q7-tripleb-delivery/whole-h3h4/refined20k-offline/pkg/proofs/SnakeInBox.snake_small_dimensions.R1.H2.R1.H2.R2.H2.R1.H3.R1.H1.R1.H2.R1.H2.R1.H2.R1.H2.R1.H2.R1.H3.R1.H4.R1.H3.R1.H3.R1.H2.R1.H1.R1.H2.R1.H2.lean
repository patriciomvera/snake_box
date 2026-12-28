import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ee3cc738e3)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x102145) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x122894)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c53867)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc157b2f4)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc4087f)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c27847)) (.fork (leaf 0x1de2fc588af) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x124898)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc8589310)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2ec568ab)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe35bf24e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea394718a5)) (.fork (leaf 0x15a2744680d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb4561234)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23646b899)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc4d82302)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043f841) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ba36c4e89b)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b924c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c234467851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x5d03a)) (.fork (leaf 0x1171a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbd5732e4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1b23542c855)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xdb5af24a)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3945686d)) (.fork (leaf 0x10f195) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19226444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1de39c678c7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe5dc4250)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb255d2b8)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b44682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x114a27)) (.fork (leaf 0x1422644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2d44e895)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13a2544681d) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b724c)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac3182b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x4e01c)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xba56d236)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xba16c2a853)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec5b8b3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe45c124e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x11518d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba15426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63d479873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc6d8623e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x20220438841) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17e2dc578a7)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12789e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xbf57723a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde1ac33863)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdc5b1360)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1181ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1422744c821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc638a)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb155b2b4)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde19c17827)) (.fork (leaf 0x1622b45288d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de39c6786f)) (.fork (leaf 0x110197) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd159b244)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43584d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce38c53867)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11e88c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102a03) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2bc4f88f)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12689c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1101d9)) (.fork (leaf 0xf21d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62744d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd85a9248)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120890)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18624c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x101163) (leaf 0xe3dc024e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0xd219c32849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023f47c881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a472865)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb5563234)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x15222414809)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11f88e)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043c841) (leaf 0x13583a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394568a5)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba24c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x6a054)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11318f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11d80a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd219c32863)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdbdb035e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b45588d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x16e2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcd593242)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023846c8a1)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5388)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1662ac51883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc3d802fe)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee35c5b897)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x5702e)) (.fork (leaf 0x1131a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbc5712e0)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12581a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0x19224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x128820)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a432849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d2394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xea1cc32835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1942a845)) (.fork (leaf 0x1622bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd65a5348)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1151d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda1341680d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc758730c)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1458da))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe24e)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43582d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc05792f0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e440879)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae34c63897)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xcf597242)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1d239c728e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844e891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1941a825)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de39c678af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b635469893)) (.fork (leaf 0x1da1b435865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e80c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2b44e88d)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2844e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12681c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ea1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd7da8248)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120810)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec578ab)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe35bf37c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb4d62234)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd45a1246)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1722a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16626c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11f80e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043e841) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f636c5d89b)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe05b9370)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e234467851)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x6704e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x20238440861)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xdbdb024a)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1d439863) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1161ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x114195) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121892)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x116a2b)) (.fork (leaf 0x1922a444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5250)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f4768bd)) (.fork (leaf 0x16629451883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2c45682d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd259d338)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635469853)) (.fork (leaf 0x1da1b43584d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc357f2fc)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3544e895)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x144858))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b736c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5602c)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63746d8cb)) (.fork (leaf 0xea1942a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd9dac248)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xe45c1380)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3a472865)) (.fork (leaf 0x11718d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235464859)) (.fork (leaf 0xea1cc32855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda19426845)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2744d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd5da4346)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xde1ac3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2340e80d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758723e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x20220430841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c578a7)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe25bd24e)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x79072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xbfd782ee)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c440871)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744d895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1422741081d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xced96242)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc6d8d3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe75c7250)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ce19c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x1141a1) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e639471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb1d5c2b6)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2c45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de39c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x140850))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de33c5788f)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744a88d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdedb624c)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1b43582b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39462865)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfa1d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd8daa248)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3544a855)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc9d8c240)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe3dc037e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023f470881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10f18d) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd55a3246)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x19222424809)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc658523e)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220438861) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3945a8a5)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x72064)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11d88a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xda1ac32863)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b124a)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1131ed)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x202384688a1)) (.fork (leaf 0x13623445883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844e899) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc6250)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c62ac51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da394718c5)) (.fork (leaf 0x15a2744888d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a804)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x123816)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc4581300)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17a2ec4e89b)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdfdb836e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x5b036)) (.fork (leaf 0x1161a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbcd722e2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12589a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcbd9031e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1288a0)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc5388f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x124818)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc7d8830e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622bc568ab)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4781f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe37a)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023f44087d)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x145683286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2b45588d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x122814)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227448821) (leaf 0x148860))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe7dc8250)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4c1a78242832b0654516440f801227f44bf89df1425102651d89b115f626b2203c909121609021ffc3c3091d0fce2ea8a2887cf221c1f343ed870a0dc41f5c30d061e08ca1f4c22310de0f9e445824c87cb17645144101945a1adc56d86b081ff03fc080824287c71f144ac893087c3120c1edc30b061208ca1dfc3cd120e28da1dec38514510eee4108a32844728d4435822310dd0bde17d82f704650bf617f82fd04650ee616f82e504850ede7508eb0852b0a5469143b5852a34821d8c2951a3d0eb614a8d1c87570a5468d426584ca30ea1d2c26518710e861328c36873f099461a439d84ca30ca13ac27518590e6e13a8c2a872f09d4614438d84ea309a1c5c27518490a061408c0e86db0a0460643678502302a1b2c28118110d8e1408c0686bf002c5ff4359853e2ea219fc29f174d0cf614f8ba486770a7c5d14337850a2e1a14bc29716ed0cd614b8b7485330a645b442a185322d9a13fcb59054209fc5a5433185422d1a197ca270fb90cb651385308657288c289427d84fa1f1c51b4329938a15ac385432793c61f644a342eb9082212c1d3836e85a30df41b842c3945a1adc56386b4856f0c1411942b58c721ad2158ca3308b60a3c16942af84a2158c4218556853734d469b82918fb60a4451942959a2e000468c402585720094160429396fe2e0403fc56d00fe28d2140cc0304aa301213acc21184609a63228a2e84cf30445408c1284cb30bc12c8c3081bb2fbc5f68bc314f62f1206ac0d517b1002e0058be917b20474005829d053e2fa406e8b9917522eec005829f050a2fa406e8beb17a22f4c5e18bc5176e2e9c1578b96823b2eb453c8bae81bb2f645c78a6d1721002e15880dd053e2eac14e8b9d05362e3414b8b7d023a099c1348275050209940058eaf1d5a2c32005c00b163509961328b2885030a4c599427585022d02134c27516a1099e1338b60823b0a545b740dd853e0a74142829705322efc5e08bad175e2ea45cc8b9b171e2e245bb8b6901ba09fc1348b4916962d1459c811d166d03765ac80dd16a50ac614f829d050a2f545eb8bc3178a0a9c5dd8ba917360abe5c38b7f14ce2e02153cbc517862eb45398bae85430a8459a824f166d0a861348b38853f2e7c12b8ba0853b0a1414d8b8a850b0a7414f828504fe09a45ad8b5d16aa2d245a58b451672046c59b429f85322daa14ec29716f10a6e14d8299052a2db214dc29716f50a665b1800316c90a5e5b8825116e50a56133828516bd099e13a8267169d09d61408275167d0a06149828116610a4e14982951d5a3aac585429580162c62149c265164d0a16133827f1699099e13a8267167909d61408275165d0a0614082851d563aa4584428580162c5a140c265164909fe13382691675099e13a8267165909d613a827f1d523a9c583427f80162c5213ac265164509a61338b2b04d209d47528ea3160509d60058b1084d3099458f426784ce09a47538ea5160909a60058b1284cf2c84132ca251639002e5108b0e80130024560800a84c7002455f800a84c3002455e800a84bf002455d800a84b70024559800a800f002454b800a800b001452b800684b3001452a800684af0014529800680070014528800680030004527800284ab0004526800284a300045258002849f00045248002849b289c5118a42848728945108a408483288c5138a3e846728845128a3c845f23d400542258fd6001a111c7e9000d08863f38006843f1f94003421d8fc6001a10ac7e1000d084e3dc800283f31edc00141f58f6a000a0f6c7b3000507a63d8800283cf1e9400541e58f46002a0f0c659000d077632b800683b3195400341d78ca6001a0e9c651000d074632780068397193400341c58c96001a0e1c60f000506d630480028367166400341b18b2e001a0d7c595000d06b62c980068357164400341a98b1e001a0d3c58d000d06462c58006831b1624003418b8b0e001a0c0c555000505b62a8800282c7152400341618a8e001a0afc545000d056e2a1800682ab150400341438a7e001a0a0c53d000d04fe29d8006827b14e4003413b8a6e001a09cc505000504de2808002826b13fc001412f89fa000a094c4fb0005047e27c8002823b13dc001411b89ea000a08cc00709e6001208bc00709e20012087c00709de0012084c00709da001207cc00709d6001207ac00709d20012078c00309ce0002076c00309ca0002075c00309c60002073c00309c20002072c00309be0002071c00309ba000206dc00909a6002a06cc00909a2002a06bc4cd0011034625e8008819b11c400440c788de0022062c46b001103061dd8008816f0ee400440a9876e002204dc3b500110256150800481270a7c002409185360012047c2970009023614980048117098c000408984c2000203ac25f000101ae12c800880d3095c004406782820012032c13f0009018e09e800480c304ec002405f8272001202ec1350009016e08d800080b3046400040578122001202ac08b000901360448004808701ac000402d80d20002015c067000100a60328000804f018c002402580be0012011c027000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x64c5164435886a28e2217c42f147110ce2198a38886310c451c461384aa184a12ec00704b918a621b8a388c4f24cc51b4615926a28da308c937146d0b6e16d8a328c1f0b4c519460d935a28ea305c9b1147500260048a128c1326a451d4603925a28da2e6c9b3147512164d78a3a86cf26ac51d433d890a28ea14cc2510aad04761b3811d17ee2fbc5f6833d023a2fdc06e8bed17de2fe42f98bd917ba2f2414c8bad0b5a2eba19ec107145104762e6833d17b2047430485cd0c060a645e58bb1067616541498335054216841988b4314b62d12304c5cd14522f145e48603053104765e18bc9023a0a62301cbad013e2eba300c76715c61daa2feca3b13ca1bd42a845fb816602bc11945f594521de42b583f28be3280c1b745ef98e61b0c63a45e185de104419245df879608ca2ecca2d0d760ad22ebc895113a291a2eac435147116862d08b56867b0cf45f04491892239d22e7c4911ce5173619e8be285270a4c5c145958b2a2e4a2e5c14f02ae0ada2e4c6af145917066c382e71b1116fe12882fb0b1916f66608735198516ee6e5888d1b9916ce36781c1049a0014121451599fa094c67d4507912e291a25fc71f145d11e61b78a7106ed11962da8764885b11944c28a3286bf0b0452c82bc867f11742164337816a089a0ccc19914590b5e51b827909560fc2153c889110a291a065ca29019e2964065429f946e09e424d83f0853b118c0a58438850b281428a425384a61e5c5164281897e28ea13aca2d0c86144a133c2d714650996127850681fb11e451740d5908620fc12040d381ee29ac07e40bd86a20d34522400b84ce16cc1328275052e307c140833f066e002c142829d053e2ffc5f68c01175a0a9c0698baf175a2fbc5f68b7f170202f42dd8a2881a72e1c5cd80d5175a2fb40698b8e81ab2ea45cb8ba7177a2f4406a8be4866f0cdc5db835f01ba2f3219fc35f01ba0cfc5e88be7001630022d9c1591891099e62e8c5b0b66099c62645b3852e306c1cd83a506db0564623429786da16cc19e8be7052e0cfc5e945b397fa0cf45f08bd917f62fbc53e8bec867b0a5c5e78bcd054e0a6613f8bb2852f09fc19b8bb884ff0cf42d985bd052e0a642d0827e8b7b0a4c5c245b38b2a2e522d0cb5300a22d522cecd09000e342a2cdcd43000a3512251cdf7076637d2228ce4508a2391a248c4911ce2128c7374491946e1244738849f1cdd12462488a3a8b333a441318e9286b33a640048e9a867f0cdc5de83590b2a0a745cc4337867e166414983368b3316545cb429396fe0a4c514807d1701056661e8c3f02b228e22cbca2f0c861e34393421199820844661446b947611ac20e89a88b2b2e3c0438b908b272fb45f785ff0bf209322c8cd811b2636546c38d891af62a946b8458f945e190c3c6841e8b1b01cc036458b946a0bc413683228b1314342e84587849a161612b82428b070a1c1354577800209bc13545738aca1c2a27eca29070e0df427e83f282c728b435881c502c609322b8ca3712662bbc49a456f90d228d20e2ca2d0a260714358456d85da0ba41214559945a1e6c31e85128aab372c6e684df113e28d22a9c1c102e5154651d89a915ee26c215bc301056d153e51c845b086d127e24f854d894628da244c4891475023e1a0808f068d15260a9844902ed128e4e184a31475151e2f6824c8a8b02d41d48372812b0b040128a3707f20fc404a80650485150e05a83728a8328e4224814f085d14fe1c283870a7b175c51440538296049c0ce817a80a3014c0288a2c814b28dc22083c907e1028605080a5046514ee1ef83dd046510f621e8447148914e651a886f15de21c229bc86b146914c64978a368a5f17ec2fe8a468a53256c4ab895512b209342fa85f7148d1486716895d1c5d147644d88a10499110e2218a388a271ab4516450b885e28e2282c8db11ca291a029c0530a5e28ca1dfc3bf085d140e2b085d0883b216420e44919cde39c424889c7146914063c786f50ed513fe255831a89fb159c51a42d585aa28ca27dcc79191d13e632f876e89ef28e41e9845b09c513d64398a3489e728e41e984f188ba138a277ca2f0f3615f437d847089db28b40cd8a85032913ae4f2840709d3252c578894e89cf186c30944e5947210b455b843089c710b451c44e19cb2097c72d44df9b960d546e644dd9c5a38bc4b4896b0499136e4d68aed136513661b98aa906dd135e6d28db689ab37fc12d8e00899339ec26444d386060dba268c3d30905133e3948a2e899b1f540f4894c899716ac501876a84c3098474244c984c23a0a252c4a5146913164ab8955148d130e4ef89d9148d13063cd8a2e897f123454a8482897b2524580894c88e311c451744b98b36155a25ac621049912ce3738612895b1284244446f93de11ba252c31f153a0c82249ca2d08c6065220cce2d083238ba248ce6f095a39c2130ce7f04c23a02243c643128d11e63cd847088eb101c4d4447193ca11be321871e88cf2154233446d8ed22bb43b7446b8df61be41204469955a0dc2233c8530481066e0cd8a2c88b306bc0eb824c88a71ab456f86ae888b06c4126442987ea2a741fb43e987d228d2213c407064d108642c86fb0b4a155a20fca2f0dea279438f441d90ae090220dca3305b22a8416a42d985b228ca20bc9c5135510563208240882728b431f86ac8823)) (q (ReplayFast.packedGroup 6 0x18ec33e47b38cbe1dc23d8c42d086109de51a8277069e0c8a278c14b09e11ebe216845b098d1eb60b4816b056d1eae3e286028f530f343cf47a78cde054c3b245798af217ac2f447a5945a260c13a47a3847e08b43b547a18cda19ac120479f8e8628b43cec66f085d1e660a782328f2f28a428187510a1e174a3c5c7bf0f921952318c3a7013a0de210ec4c70c6208740b146678cce199412047878d0a1a1c298465b836206cc32d471f8bf61c7a3c2c66509cd1e0651485670bd60fca112c615044a14c23bec8fd11fe09023b1c43f0e851d4e2bc87310cd3133c56e86688e8b23f43a2475192b2256c126474d80fe28a23a3c1a100721a4a3a2c7c10ab91d0e2178a8d0c51177e1e485de8e8309b41354739851a09aa39bca3b0942073c2444735946a1284039831a8e531e3c517471d806e1c72393c27104d51c960ce81a108211c8e0ce81a104851c8605a871f874e0de238ec279089a0ae238cc8fb077e10fc51b4717806a0594315470d9206241412041f9919e0e5451a41ed83da07e44a34213842607d44a340cf9baa375c26f8dbf1b5236ba064ca29019e299406446ad887e10ca354cdad1b811a966d68dbc8d43362c6cf459b9ac235da28ac5150b351a7e6638cda8d37331c67045878b0e32ca2d9cc9d1965167664e8cb8873b0e7464743ab98a231aa0acc15918c90e366288c64866b0a6c3548d8c85370a6c2ce8d7885370a6c19a838d075634b214dc29b1ac50cd62d983350d4a33ca2d9c5a10d4233722d0c5990d3e33222ccc5870d3632d22c3c5870b42327a2c3c39d0b3232421cec38b073a31ea1c5c1590716319a0acc36302b2314a017c24f009600ba176c2ed105a20d417485868b2b1b240dc85b2896719ac47f82550c7e1874259451b8f42146a28cc8f30a3114d64c485348a67281c45244e1940e1f7a248ca070a6509fe13f86ac854309fc5ee82a10b2a2fd21b1c27f06c613845ef445188a2124226ac4d509211c1e7158e388e0738a471c47019c5638da37fce291c6d1bee7088e1e8ddf384470e46ed9bce0ec236ecdc91bb51b6e6e38dda8db337246ec46d79b8e376236acda51b711b4e6d38db68da3360c6cb46c19b0a365a35ecd851b311ade1d08d6c852b339c14a46b599d20a52359ccbf19a51ac664b8ca88017002c64346af80163212356cbdd06c509fe356827f17691ab65d88bca86b33a241ac43a59d0e0d621cdce891d190db67438e8c823b04746374331823a31b2005c11d001631c214bc33118a90476356836d074a0e6c08e829718391ab61988c588d570cc462b43599d160d62130ce7d04c1124673584908b9f399c2e744519c86114226ace4108a10ed671f83b4876337cc1d843ad9be20eb2251cdef09aa128c6fc44d589aa380a354cd750b3b0a6c6af43a19a660e821cfcd31073d0e5e69783968b3734ac1c6429b875616742cd8d29053634e22cdc59b1a8d16766a88d52852b33e414a436599ee0d9219dccf506751456678833487571a941d5859d19de145467f459d8b3a3432352ccd90d43331434fccb10d37326c2d0cc8d0b3331dc1cecc6307170564627436397e60a820acc59502b20e741c58c1517e20d8a0acc159188116565ed84e197622f1a149cb4505250ede5a1829286b30edc1ac85991d2d0d661ac8e9e876f0edc27085991d2913861ac8e9c88a3138472b84511c9913862708e60876b0ed472a84511c950ed62708e5e87630ec42518dfc8763135470343ad875a128c6fd43ad89aa38121d0c3a1075a0a6c6a043ad8b36353a1d0cd511ab50e7e1cf83a1053634fa1d0c59b1a990e7e6a88d58872f0e5c1cf829b1a790e7e2cd8d4a872f35446ab438d871a0e5c14d8d3a872f166c6a4438d9aa2355214ac295071a1454683438d8b3a34521b2c3b506ca145468243658b3a344a19dc3b106761454681433b8b3a344219ac3ad066a145468043358b3a343a198c3310742047460c83968663056462242a185420e7c1c68365182d0a860ac8c4285270cec2ca8293066a0a8419885a08a23144401e8a28879b0f344808a368d33393c2168e508d2f37b41c38dea87c328ec25b83e08a0f372c6e685550a0d157600087f30faa1eea2abc2510aba155a2c6c307074e0dba036c25100e201b2232c79308c9160e00085828aa70e1427e452f94061192294c0390aa5139e12a84e68a0725544ab852f0a51096e12d889511f112e651485a30a05108612884b885eb094421041c7815a094404282f5038e163234ac5b70dd20aba1a2c34b14d60d122e9ca290ba62b2c1f2469382ee29fc0bc4429885228da348c6b114591a3e35b8a2c8917122c51d4483890628ea246c48d147519f63938a2e8ceb1c8c51746698e4a28ba331c721145d196e00387a88cb31acc51646578d6a28b218dc31b1469195600087ba84bf097c4c94653926228da263c81b1465098e13184c68ba3174451446518ba628a2327c871146919364368a34881f2394207464784d2289c323426b800209aa325c86f1469152e001854a8c8b20945194635903a28ca318c81f14650fc61f88a3686330c6451a431d863a28d218fc31f14690c8e1918a3486430c8451a462f84b2196a316c25100d9033e0678a2881930324514462b849e00ba0cbc19714590a8e00282a287f30fe451b43ef87de28da1fac3f5146d0fde1fb8a368327) (q (ReplayFast.packedGroup 6 0x32dc66547ed94522f143f647eb91de1faa2c8c591114921be4378a3490a31284247446f88de28ba426c84d10a209024bac8510afe0a624b9ccd1195a32da4b6ca3304ce2a7c16a4727850e0bc4393496587aa1ce2050c233014218aa330c52b0cc22586286826492bf21540d9824c92af02b44a94235846a05da4a9c0850c59251604b8099046525066ea8e331bc638941d6893991de386249bca99063d24d62b3824c8d5b118c35645b78b7216dc12049338b72249a498c291068924be51a832314ca0c72493c0e701c6249a491c923146d24b64a88adb129524ae51b89bf11f6248a3a6c7790ad6174203ec07d0e99244e224891292530b5416c842d0522251a493c7770cce1d9a492c6eb138a26d2491c65315aa184248fc6f513ca26d248ac00306b6090a489c03b02e9163e043858e922328dc13c8094921b1f5c32a4199938226d20cbca2d032e297c0cc41f7847607da0dfc3930f7106ee0dd81bf01790c9e4c18326920f23ec4f189b481ef132c1db82530329013607b804d01e524066b88d911aba166a47cc9e50c11230e6398c750372070412145478bd6151a459c279146d227613c843f057107ee0ba806102ed018e0fb806303f5041613982c08207040c0828a4491230bc4146874090db28dc21f82d688eb28ec4f284748e6f28ec43683df0e6e14ea436ca3b0942122c24681cd05f91cde17e87368fdb22341b14319946a1fb418c485b946a01ec46184ab0fdb2a9c18d47e7946a0bcc250831a8e0f0964126421b813a02d451485ad0edd027e10d876f0b5a027c5144699946a2714438464d946a21b432643b78b56280c300439d873a0edc42d439d946e0edc713870711661f9a0acc59f0edd00f634c8c5f145200f45e28159145a13ec448839c8d2f0edc34b889d1b2a368c6c787ec852f1a646308a2d189a20cc14b8c6918f923de1db87e68ddb1a5c37644a38d2e128a355c6990d5514564028514872f20141cb439f900a0e7a35bc8050d6d0cc634c833085371a6414b411d8d320472149c699100a0a4c14d45878d320a4c2c345998d320a4c2cc433585261a6440283351b3d23d6149869902b1168614986990b42336a479c69905260e721c5c69905260e2a1b1c69905260d8a06ec69905260372358c00b0d6113561db84d488a30edc22843b5876e0ed237dc89d0df51bbe44e86ee875b1a5c1d643b18d2e37a41d848f1913a3832477c89d1c1d23b62d185a7048123ae11982b711d30a341a048e582d205ac11948dd849a1d443e7894c91b71bc43798a2d0f1a190c0f682410f4204dc13a48d9846a054c0ba48d7908e212412048d593ca21864df88608327064c546819a919f361c1768d8891971bcc51748c79472118c0b284e290df2334437435d9982083c661435786ae0d7452248c3946a01ec2558318917328ec37a89e70c111ede3db86f5145d22de51789e50c8619f22f9cbef0be62fb2150ca351b56137c15048b58ea223ec27448b38a4238ca18bc44902a60b8e2178ab9086109f617082e3148901fe13e831700fe14da455ca390892052c21948a5946617046c94419876e389c20c870708a20ed413085cf09922252357c66315ca12fa13fc78f0de609fa234c38508d20dca005c6990d5e002c62f883280170cc4005489d947238241e68e0a8d3330440968c12876f1a6451c4293876e00fc1494899872a28a244ace8f06b1224e0a9845b087122462f78c4c911f22842b7409b816e026c1a3488d97de041c5f642218442253a43cc04b10e700cc3154871946a09f4437c56b0a6d21b656584f4884315f42104443888628da1cac39511ae28d2435c0370c55114e2298a2c844308844a348699472054c432c441085d218e51686bb0c6e0b0a3f6cda11b6a370c3f6486191f6183242ec6bb0499216e71387070fce10667198e350832388471147bd8f7a195242accc10e76330a150cdaf1b7e374213fc57d097d037613f80dd054101de03b8722807b0edc01e829290a7363c425cd651af50ca63c18328906731cc0d28c749063372c1b08dcc83bb28b431c894f03ba195a417ce171c45207651682750c862072412cc730d9e31d2411cc99194120865168a2f0c6e195c0ec84ce8e7b28b451786370cfa076432b451d832209320c5c18b099d06ce660873d1985069e6e5851d1b99062e0d3818b0c9506ae0d981ab0c950fde09583f6835b13d40d68536903f31cc3648c74903b04fc32b47ed8dba033c3768de30dde0eb43f64733810e0d02396c72d0e651ed6517872f0f69206e30982409033092c07947338e66291a407cdb3101b370c6ea4163821203d40a08162900b349413d8d269007094411947f188b618a2145c28b04d51fbe3e686448fdb1bfc70787e70fd738643f4ce251c651f9e26a83b504c2173c1b684c907491f96398824c8fc7328465b47438e8628e23f0ca2f0c6e1cbc33e41d183c2074433e47df9472054c3eeca390882142a3edca3b03921f4e250833c853b110414e47b3945215ac3c185d08c9f28d412683e70ad2193a3a9ca2f0c8616044f784be8a9b1dec3d944af895e153227ec16102b619421dec753145d029e1de83850bd613f2051c0a3014e08ca3b8c7770cce1dc23e4c42d086109ee13e827b14691f1e46488d109891f0e2168463098d1eee3e1855c8f73112401d82b88f6f12dc25d86088f6b) (ReplayFast.packedGroup 6 0x24e47124a958fe61fd41204a91822e04243a88969146e10fc5484959946e2564308479982ae1e62549c69f0a29198601f85d08b5316a43fa8660924728dc4ac89229523126c13c83c707f10c9620882f306492a2e53d88c3131e0e2a1fbc3c7093a0fda42dc39310b529fe51983af009e29fa542ca39078e1d8a540c31106dd29fe51984630c1d29f61e585fa86c729ec1b187ec94f72eb40558bae94f326c46bf46e98ad615ba1fbca3708820fda373c6e70dd2090253ac3c711dd08161dc820504f917ce5378a3886c70d8c06e85f317b129ce51c83c70fbd29c649483a314a529be0a98a6d889210c2535c94d15e6253a534c157029e0faa3a9ca2f0f361d4a42dca3504f2216a533c53d07e6264c01f823f02e928161bd8a048e0f0d6c44d870694cb1de43004a638dd61802530c33b1996337a52ccd870adb15b46c44a138946385a402c341154e0d0a165c2cb0579048e09183f080af0c6c02b832286cb28d42b58a588677201419d4295900a1acc65e8295199e1adc67186d106ca135c4d886d71afe1bb46c986ff1b46284c47b4515900a145252fc80506c91ad640286b494b7201414a4293900a0a4a19ac8050669296651a89c50a6d1c1e383824294af10fc51c4a5581660124315407786460c7c1398076892f125c13142258cd611920f0c22503c20932016c441086500ae015802d068101561a58055068112ee25b84bb0c15294e1be82ef06f11fae51d89c510761832369cd651b02164435e8da30da636cc36b8dc30dda375437f89bd0fd623da2c8cd810b21105e51d8841082d294651d8a03109e182246cc03b11b1293e0e7830b010a01b244acdaf1b8a1b7437686ff09aa098444a84c90b9e0ed47198e25127226f46ea80cf0b7636ea411cccf12e616f441149e194761bd44ff89e109090f361e68a388cb328b429186588897112c21f8570949b28e42248153085d292e5178821159a1cf2524ca2f0f1a2644120863d099d0716516852d0f26071241acd87106a3622521ca3908921e7a520c44b087e180a51fc49904c528f63fa852b098d28c64a38afd129128ae4df89068fe328e43f88a8909ed1afe29186bf0d2124d649a8a3480cb01941fc4935926a0fa2503c6f51431221e51a8887140d197651c844902a6142a30dc0e501d6197430d863d1441289e501891e84cf28cc16d8a6104cd1e0632086128bef0c1c30445eb945217ac561878084b717dc12d480599da08fc675411d900a04745128c68823b04746404a2598e631d46308a9118bd288e6ce83071b352886386881a943f180c298cafd0a611eae51b89d70e621cbc3a887ab0499287625789bf063d286e216845b129d28663c6866f0ec90a261488289098d0bf651d82fd0fa51fc61e987f08b63055c43c45af8b5e16c412041a38346067c52242998ac20a6250bc3b311be0dda50ac37d04f20092509cdb31c66370c7128dd5137a24e24fec2ef074627f2508cc4d075631f463f8833141f317c1c64a0d93e212dc4a34a0b824e06e40bd49f7945a14b44fb4a099ba2374c2dd8dbb0d49281e3e2864c940b0e0c52249fd86fa0dda2f5c5eb145127de516879b04e917ae2b385eb0a7907fe0fe8a6903fd27d6660820b19850c8651a832114d20c8a4f9c4a904c527b63c7876491df28ec24e848a8d671acc6568cba8df714ec24146ef946e270429841a98ca206a42e843b187621bea1cbc3b10ddd0cee19d839686630cc46404805823a320a37dc8ef0df50e864778e1a873f0e7c40283a11add26ce1cf8d6a93630e7c6b443ad9bca0eb2494c0b913651b2e26f8a35034e1b3436585068837106c49442d389d228cc4a7894b130e0a4416948d581f226c23dfc7cb0f7d1c9e11985df0e4d13361ef83cb11aa28da0f4c1e90faa133456e8950924b210449246ad8d5a28e20acc79302b121e604c8878862f0c5c51c486190c228ea4f5c8d514751eee47e87ba89e313c451c479f8f3e28e24efc6df145d1d8e3b18a38886f10b421b43e387c628da479c04911e522461ea88908adb20b42b688350e0d19961e482f104e2160a0c9c1931459156e371855b0aea0a6213fc27f145d0f161e28301051a15da30cc6e70c3219943094745907e1d1224fc49f133212221d5c6ab07550bd62bf82f48ac71b8c2b146af8d5e28ba2e6c9e30b9927764e2848493b7279c24240c7818e29124e8c3d507ae08ca4e6c6eb06cd272e51d853b067924965018924939316ac3c686f50a99271e51d883b13c621824e1c43f085d26f66f183ac936326c451b49b9889e098a370c63d0dc226ba4d9c0bb0465144628882b893631d443118652935f187430949ad844209324bac27d0581196635f86588d1f057c09e868e87a30f3c1e882328ac7158c4ba49ab87520de22d6c0ad016208ca055c0ab0b5a28a2376c6ed0ddd26a66ae8d6491e702640a4887287170e2c47984fb1066317a4d2c7f30fea2642478cdd1094723c46ef84a2932b1dec3b4499394520fcc561853c90bb1afc42e49918de61bc4120498f97de042c5f6498d847e1da63b48ae90ecd1efe3be87bf0ca9262e6c38aa51b11262651c8449086622ac3378a2c891728ec19e8aaf09151fbe51988df0fdd26163c487750ed505f60be8a5d02f525fe3b28acf0ed917e608385f9145125e62d2855f0dc625d24bbc093048522965178cad0b7a)))) (q (q (ReplayFast.packedGroup 6 0xfc2e8432d80a20cb2509c22b044d225628a8aab0d3f2d1434f4419912a36bc0678e2d1c5e36fc4de842512d624e448a8a130831288e5e18c4d16b613ec0028a228aef0f442bb421f9aba28cc6b985c1043d2d5608f85d08287050c2e8498b989a28b4630883316a92406570898b12012da66bd8b5695df28ec25b8aee90f30d8c43c8bc296cf17ec19a47958f2a28a25b2cce314bd2d8e1d380b5056e0dba2f0c0790bc11c1e36f87790ed50d861b0870692eb0e0c4ba4b618f1a26444bf479580761e52474c4b704660f6c474497780aa009c4bb4b5f98fa2b6a5aec82512bd2d6e5e18a29189a13ec1c5881f0b252d4e1858b5296b3165463a4b579b1e2b822abc5750aad2d561c684fa8fdb07340e78232884303743f6842117b10abe37182ae96a702141a04b518de610825a7cab7056d2d361d385fb06dd18ee31d895b0c461cbc31746d38bf6254a2b6cd7f0d7a135c6ae8dbb1aca1b4c6bd8dcb1b9a1a5c4508d871afe1af426b8d5d1b7635943698d7b106215b434b4b4b93ea215447bcdbb119e24546c986d715aa1bb46d986ff1b8623da5a4c37b070628140d1823902f92d1e27d8ca2968b13ec2d941e786fa25540f387509687250466584fb06ba230a5a0cdcb1b9a20c43834b3f874e02d41b74b3d9ace35ea383c8a10e0d2cee2b388a10a712ce66c78ae11b5d031606280cd02f52cde40e81dc966b1d444a6406981ae03340348a0496671de45314b3194660a0c16f82d8965f2bcc002895e955731cc63a88c304ae1b2219dcdbb1976208c6718a5f136232dc66586c11afe337c6c9833b15aa359436a8d7b0d2d25066518aaa91ef250447b451d8a3a28b2596c33b1946337c555ccad114a32dc5554b2b99be0cea037c06f0c592ca61438340964f00e417282bc822b04545224b25850e09aa52ec4b1092a122251fc29105b125d611e8a3e90a7281451f897485930b2401b836986d20ae2160c85315c10afe1608a5d057d2c8e51b849d025611341e883f083bb07744d64b21946e1134398482b815e021407947e98dfe24e43f488f68d4317046ae8dbb1ba220ac6df86a11b5e166c6d4851506fa1a7c16089f506ba0ee219bc22d03920cda0f3ca290ace14e40d885d703ce0fca431ca2d0f1a218a55ac09d08d11afe35f8a2c905736c46df8a09105637424eac04901321c5a248c4910a2d173e2e78232806b00d401749cf93aa273c5234731956a28da0c5c7310315087e2cd86a0842b087c10a84f48f2b0e1415c40098f2a002258fc6e5145d2c7628785ed0ba51ef63e587bc9637088c1264b1986060e143184b1783921d9a585c6f90c7a184a1fcc3f9146d0ece1d98b0a96231f3c416863495db1bcc58841038206034a20dcaed08352636116898c960f2b7458340c7807e031a0a1c14307e5214e6b98a331aba17044294371872a23341b84b15919a1742589c6c90b912c462bf8298866f092c19b42ad855a1a4a587c23f045a1dba586c3e70ace14e2565c5ab15952c2e1ca88cd06e50106160804105792c26418824306b7372c1ad8dcc945720ec515451d8e7a165c110851d097d2c1e084811715e1141628288c4960b095c39149159b9637344188915034d2c0e07c810f15e110862b0842092b328dc3e289588cab1f043ea865495fb16cc46184fa95f7221c49a488f8ace223a364c6c90d9e093257cc23f0ef6019a579ccc10416330a578c75112a213a43e7863b04992bbe181828095db095c1dc49678c7613a23e9ca3b05f21f4a29fc12b14f50b4617782d0808300fc29f4031806201024b1c96312ce291a575c7c110dd2ba640e824c8153281452282c101520de2164c0370c560b2415e482b89be36a2396c7310e5e1cb4415824c95cb04ec0aa85c88b9f0f6c2c140bf817e1ee2264c5cf0991031e15c82bd0182031a550c7d90c692a7622f827c951712bc4eb83f094f712bc4df83f08a870e9c2a14a23953a2a2a3f6ca7b0fd91b4e5118aa10da52256550889487172a7453d838a852b288c5508294873b2a841ce44199542106234bca2315421a5a01eca7b153a00f247bcaa111ed1a8651186a08dab288c36a44d79446135a2c3ca7b153a161a2ccca7b153a166247aca7b11e9168653d8a9d0b41037653d80dc89f72a7427d46b1953a1ac2005ca9d0016325c655426195420982264caa109912b865118da095bf2a7464a4adb953a324a56aca231b452b4611c819f02f5198633082c0959f15ac3bc8abf0286174255fc7790bea2afc2e94041808218aa565c3a906dd29de1b88a7706ed19861ca866095930ea405a836e958f18e44ad8a6a958b2af41f54ac3940a25d23f2c72f0fc92b0601b802e957f00fc1ca82b8957b00dc059802e957702ac05a876a956f00dc52a4ab5825612741f84ab38bf60dba19ac3a709a50a4e1c287b883fb2a745118a7b05261a84551833480cf049c0be806703f92ab651d8281039a0f6a555cccd193216ca554c20714891a6e34d833a939b28ec4e089cc954f121457f85f6954b15f454a49dd947621044ee4aa39ae2262c6b94aa1945e39dc4f88e78842f32f44b9420f84a6085c3b5420b841e082c1214a9f946a20dc466864a953b322437b8c8a953728e422487428def1bdc5174a99879a1e72541cd8705ce3622374ca3508f20ddc51483870dd10fe61fc8a8307e9284e6e88a12952f) (q (ReplayFast.packedGroup 6 0x1e842ab84b90d9200fc2a441ed96c21e8412885570a7600dc0598693102218aa0dccd5d189a0a6c08e8ca5195a32ec5178c5f18d20b3c1c68adb104628b46508cb71686297c4d8800b0d661adc6b88d7f0d7a190c5b78dbb1cca384c2908e2103da35fc5168a2f0c861e3473285211c4211246ae81bf037228b451786430f1a07242568b1d141a236c25f85971012064413a85c915e21d7c3a58155084106e666a8b2b1aca16446bd86d50d2e362440087ff0b922534506895b0e6e233c01b81b90d2507b66d4856d03da2cac418835b19aa230c40184fb000616cc1ce41ed9aba313414d811d001632943598cad197628bc62f8c69059e0e3456d88230d6e28b46b88e1305d235745b38c4d053604746528cad197628b451786430f1a317c634800b0d6626943f982cb071a07b46c4883510021ffc13a894d0f421d7c2ab875085d3335417448118d922e0a210c15f0ba50b3e51680dd06c62f645e289f716a22d9c3358a94859728b406e842117b21e844fb402b87be0f34224842d08c6204416782cb10160b3401b853b07b628bc1288a2d0f1a190c13a8a0d0cd600ac54a836e8e2328bc01a84e1147204dc1ef83dd085a2e143218641145a2d9c54a825115da14ec4ea8a288b5b072411685ad0e2100d65178a391466118c09b80351b7628b41e684e10a42326471d878d027227c404b4803845a28b4321878d0892200a04bca330b8235cc6ae8c4d053604740058ca50d66118c62f8c690856025c1c68adb194232f44b986b70da228b422f84551cca0f1c70983df07ba38842248cad196e2d0c52f89b11afe364c36a880f19aa2cac6b28d7b16ae1a5c5b58dc30dba033c1cb87e9075a21e41648ddc90f328cc224809916ee0c0c29d8737039e36a452e8daf158636fc5048b7f084a087a407c22d03921124181892914ba089c12388529007372c6e68b0906c2049c0fd881d02be236401f875f0e96174a256c2f30959025e1b188791786025c29d41ed995a384c56d8ca1104632dc35b8b430da2297c26b89b10dae35fc3768d93101e1fa201aca391466118c09b842b09c210b451783cd145a190c4f781ed1466200c3d0825115da14ec01a8a28900728b432189ef11b61e3440e851c826f138451c8449085a1e7c54d8137155a200c5174aad94721504224842f02ae0f6c09b8a33164a1fec5a64803945a1e3413a864313ca202451847fb91f626fc5138a2e826f28e454d8a2d089210bc0ab85410f3e138421683db05022c7451788db0f1a09d4321881d026e28c428e82910efa09ac40144e19472112455c842f0a82138451c8449157210bc0ab845b1466117451685410f3e0c5c3fa87f307b60cbc4b28a030466025c5148b61145d1386534896516cd0cbe25b8aad07c104e62168463145a190c4a381ed0442202c19784e10ff61fe409b813904e9229665685b28fc3133c56687e08d8f229459546c58d8a1b1c5234111952621541ae8b5917de2fb42c98111000a2bca5c6c77902b12e2e06e838c96bb364c56f489585f2128e1be8a76873b257c34d42e9995a32841748cb716850ba66b88a331aba2d944d88d7f0d7a135c36b86ed165635942c88d7b15be370c6ea89bd12720e7470b84a31ba236fc6d78b5715c2361c6c488350b3620b4174895f11292d0e4a08b43199613ec0028b5c866f051c19b4b8996d6370a5c3c8fb144d2e164f787d914612e0e02885c88ac727bc2b181ed04812e066e28dd496ff31cc0de8c74840b3264656851484070814101827c96fb043c07a893495db168c5764aa99982330c1088aa8878728dc1e18b2096b33134549851503662b565ac8c728f7f31cc3648c7489a70e8c26946f98c4618ba1c9c3db091101de51a839300ed186e07886f90c351ad607380ed0f7d0e7e35a839e94b7296c1cf46b78d6a1ada1cdca5b0d6d0986130839a86db09841b646d595aa1b525b5cad51b692b7e56a8db286630cc456f411d823a2b7a52fcce514bd2b6e63f8ada963b27c4517418b831628ba565c5ab06062daa553c5ab16d529be0558aca8df71bec51d4a5d94ba28ea527cb1d1451195647e8654947b2a9c51d49ad94de28e24baca3d1465235608788d48133113c4ba4035813200d2107c0ab041d0fde1fb8a3684b7234c12d4097812e293a3c2c6f111fe19043c2432f85220cba0a8c15113592dee51786f30afe1e34237496392c638ba55bc49d067916861818b4c810302bc037c08100dd14562d085148293052455b46618cc228a25bbccc1198608441038ac293d328bc4f7878d16ed0ab615582ac801327a40044b79825a05f2330c661057921d61f387510ace21d23a6c74d14510f4624e83d106791fa67108a371c2614843f4459d89f61672440c5250a2521fe440887f14612dde32186ae901f2b5440789bc852f0a5c56d4a1194222b6a570cd9115c12dd62cf878f0e0d2dce1818b3e96e31e344bf4365870e0df41b2497792ee0d2a5a9c2ef06fa0dd2560cbef02222fb2541ca331b762a0c34b4ab1875e2d4a4f6c8cd0ad6275c3e0886f10ea0bcc55849ad81622b02388c24b044d1a7e2d789ec8b0b1ed44d6411597da044c08a44dd8fca1c54388822082bf057c09e85c8884b1a7c28a44239c5a38bc26e842508461612558cab106950afe16282be96df0464084811711b92db61d08e2496d702ac1d3836e96b7) (ReplayFast.packedGroup 6 0x2e455c80670caa10ac1e68a290b5611242168a2f0272025c034824f006e264434983690c5601440c28a2d0f1a190c13a85c90f42033e2ab86c8812f26fc51340699472009c51480b9079a019c32a8a2f0a7616ac1ef83db039e10b421583dd14ba01a422b8461008101a61288a2d0f421e343218275074e27dc028852b10562644120871f00d22c3c5bc861280cf02e41e68067137e289c5174067946628e405c84490a4210ac0338a39146602e42158449059228e451980b907be2ae41ee83cd004e14ec1ed8251037e28ba033c2c9146631345e183630756118c62f838d15b628bc29d81cf07be0f6c52e8dbb1cca35cc51985c11aba313414d811d0016326465286b3194232f44b986b70da2118c5168449164e117c22a83c71c2610ac55c83dd1c7632b404b8cb708e62d0c52f89b11afe364c36a809916ee2b0c11c8b7f00ce13ec58485b30dae1a6c6b28d7b16ae2dac6e180cf072e1fa41d68dd10d4236fc66a8daf14e236a20dfc463145a28a446685ab085a27bc3c68643143628c443f87d7118a1e8438f8a0113f620740f38656825328c440e80bb8fae1e8205cca290b5628e42248a4d15361e7c51680b90ef204dc51740b9817228e454d8a2d089210bc0ab8541149a28a421680bb07b604a413582910b560f6c0cf8a03140e28ba05dca39089210bc0ab8541146602ec00a85ce833f0a0458e8a2f0c8628c2094c0270caa16ac51c8541089210bc0ab83db153628b4526879f085a08cc12880d11406281c51740d1945a0a0458e8a2f0f1a09d4321881d0a561df44c8851c817735cc51c8a4d19aa3574626829b023a002c5e1836307562a6c62f838d15b6329c359839b146617043688c99194232f44b98b65136235fc6c986d50892117c22a80b9085e055c2a08e3b0466073c53487fb146602645bb85c11ae632646ae8e6505fa0a0419e8da901a2127456f8ac31c262dfc27d8941165635946bd8b571b5e371436e81290d5202ec10f41299bae0e5c3f483ad1412087c05dc8a5152502e651c8541089210bc0ab83db12ca28e4224842f145215040ab8233039e293454d8a2d0b560f845018a07145d02863218220805702e405d853b1499009e51c84490056067c050847f004e0a4c5148acb02520e5453b412994522b3c0df4027833e028451c842b079a00ac22482930dd6280c515892513b228a42b587790b5623341f986610ba22b3c01f812906560ae428b853306ca0df43e28539036208bc34988a3004e0d820f1c36d0749028651c819f07be0f740508b66837f28a42b589d70e9a00fc094832b0572146c1be87fd0a6e1f043fb40c38c862e1205fc9d712b61d4443a891d035e15ca050ca3903c628e4216819f079a2ae451780a1145a118c51981390056118436f842b07be275c224856b0ef216ac46681bf159e00ec3dc80bf0732030c1c7891302ee06140d18717092a12c40ef839283c70a4c51441bf8fca1c2c311861d049a156c54a4139960e2dba050ca39048a28bc51c819f1572190c3c6802b0dbe10ac1ef83dd079a275c224842d0ad61de42d588cd014216ac51786430f1a12cc36f842d13d2078c4f785630af628cc2c2866d08c62072050c13900761ee40df80bf10de088c0c587c10142030c3b781770f42061c36482510b9208d429d424594520a4a11ac05110e5028611a81870d92195c2e487a100a209440504139919a16ac01587790ad628e40cf8ab90c861e3425986df079a275c224842d0e9a2b3c330803f02520cac28d87fd02722a545b7855b0fca0914126413994661fe409c82c7058a27c44f642458c461c2a0f1c979170a06e63208a94833f00ac51c8449149a2a6c516879f052628a43bc8acb026e28ba0c7c6eb0ef20eda09bc6df01531e343b7402b947204dc1e683dd07be00ac4df8a2f144e2d9a01ac0370a7500ae51c8137085606e423084571066138401a8711005635c473283c707be0f742908c4d053638ec5178cad015228bc51c8137085611240dc87471066138401a8711005635c41e38e1307be0f741e68c4d0536047464c8ca51c7610b40c781870f1a190c3498037007614ec5148bc304a2073c1b183ab16be32840cf822d1252089a0cfccd50546377445f89a50fe60b2a054cc6118d22d7c0548cd5048a377446080418606052429d81cf14ba0c0c1ef83dd0892052438f85fb0a7628145a48953047209240cf807d03c60ab412e8113008109166ae8c4d0536047464c8ca51976208c5b289b100161acc35b8d7f0d7a328465b8dbb1c2638840f68da9037e137c5e18363131625042d98b2b1aca16446bd86d50d2e1b5c6c38d89106a1bb4416895f0fd22a4c4de859b1baa2b845c440a9889207241168099060624a452e8227048a02a2165c7a112fd0a8e6ae8cad197628bc4118b651362313414d811d00161acc35b8cb708921a4c01b8e650a4238840f68da909421cdc0398b1d141a13a414887ff12ba362419d89f515e6104419282ad054507b66bf86bd09ae15b45958b4b199506e65168a3909c204dc01a8711005610ac1e383df07ba0f3464c8e3b089210b4517878d0c862dbc0dc8ddd05261e5445f88c1115a26943fa87f30f4607b41818a2d0c8610ac1ef83dd079a10b40e4892914ba089c1658051101221ac506853b12ae1c7c244806903de05f2165ca2d0c861e3413a85c90e96))) (q (ReplayFast.packedGroup 6 0x2c1498a2917860d8c1d58b5f194e32ec35988231aba2a9c35b8b3f19aa2d944d88d7f0d7a29dc1be8da903da135c47b8cb700a6328c650823f131602e464c41f5805628ec0e98841060e2a3422083a50ec60f2c5a641d3805628bc51d89e50dea218451b844107f2280c54683a50ec60f2c5468b4f1699061651d8a0313b906062168a3882db364c36a412f952616f410240fb840a161c2de8a9281a3067446740c1888208b41ae406b95ea2d5406a402b947200ac51786f5147603ec0358a2f145a0e744c3822100561bd451d83110de228e40c086f70c860304519812f049e0ea454080af0a761124241850b13e203443cc412f947228bc110839d00561bd451d831100d628b44c38991000207d40cf83df16cd03ee51b8441078e1cc2068c28b1461030651d8a2d130e025c00081f50a7e067a035ca2f145a0e744c3878d01a209d4028802b04421bd451d83110de228e40c086f7107e16dc06a8097049e092452e8a3308be11541d7844901820f741ef853b010a22ec2fd882b131a03ec0358852818328e4519851d146e0ebc52e8a3b067a067c2c1849905220b64285814f0f321c7c2fd80851056030407d806b148903465178a2d0056088437a8a3b06221bc451c81810dee0e744c386430cda1e8406a8001042627c424183df16cd00ae51c802b146e110411080d1109228ec1e3873081a308841ce8a2d130e28bc3c681d3005628dc0688a3b147211041e3873081a328bc13a8471079a101c4cf812f0fbe1d92015c0d103a60e745178a2d130e08843c6846f074e116451d83110a4228e46ee8643189a0a6c62f8c69195a0474005836f08f20ddc055802b14522f0c1be8cd50ede1de41b18da919320e346528adb084232ec3598b2b10462d941cf89b3030a158c128816d01660d9425f456388b228ec5178275145a14ac3be80af01660d9428b41859cca38ec51c8cad145e28cc6b985c10a3a35fc3608d9303090d9629d836488df28bc32189ef08de21f4518453f87be2d9a22cc8fb08e1074e0688a39145a19b4110866b11ae28ec1ce81d3147228b4336866b11ae28ec1888a2f0f1a190c22c816d097e27c414083dd07be2d9a22cca39145a19b433588d714760c444c387a1000207d40cf83df16cd074e51b8441078e1cc20c6c3c70fb9034651c853f145a28bc1ce8643130e1e341108843107e1e8432b881d04ea210451d8af5108a025c29580d108921e844c38a2f0c860f3421583c70f0228dc09681d3027223742998a290b56159c53384590319034651d80d1164114fe519845508be28bc516878d0442210c41f87a10a36210451d81530cba0f741ef880e831b063452445338476244a28eca3b078e1f744778583039e1e6228dc8bd11761d9228bca2d145e190c40e81d1897e074433e4471945e2794516864308e222dc40e81d1832207421aec12b02f506ce0d9835d15a91386414872c873b08841ce8311096e13844208281157228e2270c31114722ae44b28541169912f61c28a7688e728b429685590d3d0e761108a3b107628bc37a8307145a1e341d3839c884332646568a2f15b61f8c5a1441f946635cc2e08b68881b0f9c36682a688031bd430643f580de08ca1acca3b0dca1faa18ac8ed14c9088651c838f147610b45168a2f06b2190c4f284010f1a1bd420f859713d6064451b844102560fe45018221145a1e34321815f103a1d743a48ae50ba508860e883cd132e1c643d483f507e2172c39e83a7049a0ddc4b48387062a085425e41d1929e08840e8824c880328e414943f994761bd44f58a3713ca17f424283cd0a7d0e961e4842e873b1034238840b0e650d6651c8ab906b228e4517838f14761bd44f54359946e110420083f884c309841ac4399880e289a1c9c7790b5604da1c7c027146e0f1c220873086db1b3c2e442c78f422072100ca2f0f1a1b7c1634115822a2fba090c12104010da63cc842e86cb27c414041b7836e090a1adcdd107590c9617987da85fb21542c942e9945a1e4c44042cf927e1722165c9b31afd0b266e983ac858f28bc31b872f0fc10ab61ef853b07b6254a04bc09714590a8e2598240830b135c56f8184849328b43c6866d0a4a09d2122c7a1103508d656684ce843f17ec4d540d1945a1e8406841e7937e2e1a0dfc6b50499062e5168643103a195c362824c822332b45178c9918be31345e18363071a28a40888a2c830b384c6dd8dc30dba1bb43f48185137a21544fa89151ba906167098e211ae62a0c3f48d7b137a359c6ea8a9310620d6c57e40c7945e2c740638a0c8223288c2d98110818f0a4425f8087069102fe25789bf0915025e3d08097048102e63d08136804f28e41498026812f14ac3c6827480d31f0448640678dbe1f9438540279472009c03383dd07be2d9a033c42d0a822a6c033830312ca2d9a033ca2f145a0c0c3218b6704d60a440cf89e51461009e51c80b9145216ac01387790ad6112403388cd0e9a00fc15c8acf157e275c55c83cd085a28bc36f81390fca1c2c311824d03620df429c4067947210b451488cd01720f3455c80270ef211242d58abf159e28bc36f8a3308c628b432180670f1a025c3a6803f057215ac33089d708561a4c164837d00d2062c58e858480d30b1c162845f07be112429d83db039e122452e8977093206dc0634067817e29aa013c0271472) (q (ReplayFast.packedGroup 6 0x55c43541918cfa064425f44cf899e19e433141cb839628e2194c0b505d5072e42087f5070a28a42b58783071223ec4238307109218944e083a70b1a1a6c05980af0ba2050c37586670aa614341948a2111ae18fc0e58a2d049a1abc2c247f590820c1c53b46af8bbe1d8a2a9c841060e18943bb89c10dd615a438581af0aa6210418383a708f1154e5148aa70aa629da110ca39087e08822f2ca3b11f62732149c443052516e62bd888b11050dae4f787d912910ce651c83df0e850c061d38b5284cb28bc58e86430d5d07e6180869a820b28bc4f7851681c7115c2308a4481270f7c1f5406f860e0bbc4f58a3480c3213c46f80610b721fd44628a0280c322bc0498181135a024c4c18a2d00de28e42dc824f00c228ba049c5b900de28e4127809301c6018451740e381ca038c0738097145d024e3fa806f147216e40fc87d911be0ce4082844880df1fd451c84490cda28b40a581350fb2237c3e1843080c728d4177874880c307e44f1884f0ed21bd40308a850c120f343b14061946e23ec03081e70a3a2e1c2578449146a0be411f874301260dac1ef853b07ba018c037814b0bc90416263882704ca0b9c082436b8dee20f219cc0510a56149c5168721016a0dac19c88188ddf1bbc51b401d93c6007457386088fbf0f3447d87df146d20f62408608906b2c7425b8a30905b004400780510bf621aa414c78d09f1208e51c845d07a610d240dca3b07a62bba1bac3a706e9204655b8a3a901f0adc5a64809806e07ea388c3a714a51ade07286b686630cc4639811d053631345478c748ce328b40a68670865700fc19545e58ef21c422d6c1470b5901be00a806e87a308342f2411987a228ea05cc11901710cbe1978a3a8e931d2451a46cd8d9a28e2016c02d14710a0e1418a3285630ac4519436786ce28e207fc0ff1471011e0238a32895b12b451d43a5874a28e2401cb11146500264c080089003045c5be46b5889228e226dc4db147508d651782350cf903ce12980f28b9b20f4576407980f21ad200ec5cd1475006600e801911851ffe010801f11851ff651a8273069e0c82235ca3b13ca11aa3fdc751049a1f4449642d7946e04ac16b42bf84da0afc3a042d7889a0b5a3fcca3909c62a2431447f78dee12bc4cd833c8fd310fc31447e194720f243b14213842628ea3afc75f14691f5e514877b028519e637b8b1d133a120a309c613147519de33b86790ba110b62168a288f73084c51d47a7946a09e427f479594ae1d0a319ca3b0fda1f4a30bc6330c2e0912138ca37095628dc13880a48d6f18fc35b8919129d1e0622389f28e231dec57c871085771bac4e0860a820b00fc15d4093946a09cc082809306411dce476846c8ebf09b418d475d946a128417c831a80df17ec0374375815616ac1ba474980f20d4c18f451d8a3a28ea083c1070bd1032e50186eb1266032a399ca3b1406213c28ec51d15fe22e2398c6eb13821832396ca39087e0f1c3a14401947627942004717895e1284305444392e2110a17ec0fb05fa2a4a330ca3b0dca27942044199930628c2030c6eb0331017602e8061032511160a1844486bf0d7c3304133945a1c8c1218133032d1bbe31286ee8abb101c120841d0ab907b63a381ed15a11c463a38242857325e45174123946e11040918a36812b0c6c15c807d16b5015e02b8094825b04b4312817a8dcf052c3d38a2c805b118c01646dd9382213c48346cf8ee61e243b5440f8f22103a232c7a108c919d613486748d9b117445546b78c7e0912052ca370256029235aca35126e0c72350cca1145e32f441140c39306030a34fca290ad623341f9469b81560dba34bc7a116e111461da84508cd328e40a584410749195622b84308a2b32bc28a463792c638b2316c3cd078e18320fbc07103ed179652a823288a3114426481e287130e2444c406d946a01b43168a2900fa233429c40f3810e1794079462394761bd447c461586fa2272309c6f50c11173e177871e8b6f28ec4f18a508b37112444942b1875e0ac20fbc12b03ed16461ca8a7680cb01941f8458787d60d722c2ca370f8a248a16fc30116490a0e16f828283cf21040f3458389ae1b5a2b9c561132515b637b8b1686cf004c00b836684070b7c172820286cf0f7c1b345638b6208ca16dca370c42256c2b842098ad21c2a101c20904050a0e14182da80d323f4034453f88c603fa25aca370ea218544ac84b4882f28ec3758a03082d14c651d86eb138a084a28eca3b0dea276a149c531148100b60a5802c841b05941494209841a0824121449190662d7a237ce3b076910b63cb85030ace264a1fcc9d710e10e7637b81c90edd03fe0a58a6c81971ddc373876680c728a44a2823300da00a403180ff01950d9e23188c70526138a023c04706cb0b944b6435d87522aca149c15d046508861e38628842712145808366840b1de42d5876683eb28ec47d85fc83db049c12140f981ba0d8c5ec8b751789031e4a88add129900ae0158a38816f1244196409b816e031c04d40b981f2188c03340418cd228ba015c04100562a6c05c83df07ba2d9a020c02b153602e41c7846108ae2a3442088bd0081074e2578488817328e42248181145e00ac22e8a3b03ea28dc47d89e508c628cc58185211c26074c71d883b108237744238849060e35c47108e63106632b4626829b023a) (ReplayFast.packedGroup 6 0xbcc42841c59ae628cc2e086d0831328d40c4838e805b00b451b418984f614da0c3c799086105f61a48345010e2c7425f4171945a317c2f788c082df1a845b2415983c215c2083c7570e9e28ec4e282eb042503f651485ab116503be221854e81d3091c5094079882201e412140df963a145a064c7750efe291a00bc017002228ec1ec83e0813b28cc3ec898312e9026e11b844f092d023e51a82ff0e6900be35e86c1154635fa00cc0191472052c01781de803300645ec80dd14221bf44c58c5f189a0e3458c8a2280b30a4441a4055809e118c307401980b22f141b18a110dfa262c3c98a29005e1bdc0e48a2f1472026c37b801900b22f141b18a110dfa262c0e48cd51656073c3c9808f145200bc4c587531472158c1438309075e28bc3218c4d075620f43fc846308aa117c62f838d09f610846398c75104a2dfc1de859501d2015413a85e304c9026e519809d0b6a03f42be80ef1406026c1ce80c90296037c181810681fb1bdc51786430f2603f425f8b1d06060a02083c70505022c742cb409b946614b44c1866b01361e82077c225146614b44c1809b08c9016602c8a2d005e2a6a06fc1c919aa2cac6568c99194232dc6658cc103aa14ca04ec09d066901660e68058813728cc47387d5152a131a02cca2f005e026c02c8a2f0f36167c3bc839c8137072466a8b2b013620f40e4879b14861bdc2978106813703bc37b8a430f3632643a98cad0c86313418183a702b228e423c883d066a2d9c53b87f91786037c1b18a11075632842108cb7071a332c62f8cc1198608443a1866908c2081c51b843d11fe026a0acc79b195a190c51c83a70606167c37b8b0f08f220f45b38bc300020d8c1208a110a4a0ba465086b9029632dc0d28ccb198207540be41078f36190c1818281163a12fc2f18a9b04e903be32184ef04fe2c74181828081d3020c2d8856307b603a41438b1d069207441ab8447153103a611983db165103264c189f680b300bc33781de8033006401787f8807b0d8c1c64019847601645ec80dd14221bf44c58189189a317c1c68a23111a00f433784fb003220940c38779043228bc1c986f70f1a027c19a405983020bb411d802f189a0a6c37b8a3902a6052c5448cd5145a317c3ce8b2b0f2631a402c8b8d0b3e05645178421071a0d8c5e185c5043a027419a405985da28cc11d8a39029628b429681530f2600bc544879d0302071462f815700b2313437b8a29178a0d8c508838d0dfa1fb427d800118e60064412816f02e2061c517855908e616bc07788e7145206041f5809d01d2146c45f88af0b021ebc14481070f9a09ac064827b0c9d08765198a2d0a5a156447382bd146628b4296879b0af20872176c02f1472116c3fc42bd954a17a2146ca390892208a05cc7790ad6275c05c423b805e077e51c8449085d03be04e83ec81d30c3425b828d0e720e9c02a834b1185023e00780170fd9022e2d5870680b716ac532403394721124219402f847600bc51682970dfa262c1b188f3178500c606a8026805f08ec017801100b617ea017c23b0022003401b8031005e1e6451c4031847600cc01b81df011611dc23e8c4d1466260c29688e71472154c22480ef01d2012415e8c5f1006023c22480311785023e1b18a11071a1bf427d87ff103e2aac1768aa1011d077e11d801100b617ec19a4033947231345ec80dd14221bf4260823b02ae00cc62f838d09f60064412818703be14ca019c4c1047600cc008800d00b60f42260cbd9189a037450886fd0476288c1c6814918bd08ee3f683dd147107ee41287bf0ea21f2c06341db826e28ba0c3cc990392328466a8a2f195a32dc5958b2f1995022e04587ed1472022c02d818701ba0d8c5ec8bc3128a1124018418794221bf40e48cd5030e2caa018c15711e628b4260887301d203bc01983c7146e0f4c23b847d079a1bdc11d8a2f0ea6023c0184187931628e40ed898b189a0eac51c81570046112421881770842061c34941db82ae076c01b844902ed076e0ab8c4d075610841c68c5f009221aa0bbc1db03be05d2018c0310c8618ac0bb81fb00a2012c024824314661ec412b813916250d2e0468091069523066348b5e830f061c50746118c2228da37ec1c919aa2cb22b9ca29119a16942b9461781ca03ac07886fd0c2d22f6183884f159122e637a8a2e91672c5451448ad943e28da455c181135922963c984f889eb28d441b84f4914732ec667489d95822cba0ddc02b0c1d06de1a781bb036d226618382f31479224e1d18282910329645ab41318262066a43fc56b0bb521f64218b5090f321e451c44c38986291c4db89b490f3118c07f42dd87720b72201c3cd0302100c4a84875805628d2438c751018d216e4f28a2e90a312dc42844d189a228ea192c32514751f461438740803b007451d46458302118c4a48a2d0fa21e84574414182821912395c24d0fca15ec3954855895226e2313cac714590926124877c8c23184456b86268b6f0f342db43ff89360ffa429c407003921161d1837687f7270c51c429f89360a7c13c895d07f520f60c087f88197215c42c866701950c6651a84af138222cc18c465384f609e451b875111f6194a07cc0f91315209e1e085d4903311240ce8692814b28dc13780a48feb216c51a467d84de2c921ffc4b707fd134625b84d08cc71fb41ee82808aa7))))) (q (q (q (ReplayFast.packedGroup 6 0x13b40c9826900e628cc0818a3502960c4c0478a4c8207040c5174121946a128418f814b040a28d404d86a704a601440ca845708c202f411580070b561de43af856d0b5a081c090410384a601443c7871514621f3c49887e5016a12c409e810307c904b647f89ae81e7112451a8a3704f2126c1e3805680e7052c249404d946e0f1c0f44007947201340a68a350d4e094c028844901e613cc54d83cd078e1ff425084c10e921c8c0ca846108ae023c13d812d000e02f418f807302fd001e0a685ab0ef2001c0f686830c7e22b43088709145e1e443e385030bb504b63fe87490e46053451a812d04ee07ac18f408f88921f9c047817f83e207ac0bf853a89e728ec47d89c10cc228ba13bc723029a19ec09681ed047a02f2079c449029a28d451b827906421c94079812b0f4e09fc0f585df02ff00dc0bf40f385ae28d2026ca3901e609dc51d83cd09e6081451a86a700a202d402644f3946e0aec4f28a2e84ef03cc1028a3907be0f742d6420987be0f742d641e985ae28d2079ca4d0409013625582770e52094c1d380f3009a1c8c517819313ca19d20d5c0b519a9024651a81ab04110236046809103d1130e181837688ff0394073858883eb23ec2e281f4887b154422789b487870f1c1e98b35146d0c762dd8dbb1b7d06de51987d50281004e191892f063a28a403e83950ef21742007ca390026003c0a781b68733123c64c86a086871de443f430f80a216d20f4c343155e0d22078c44102ae0b8a051c65f10c5009e1878027150a28da03dc0850b7d009e5178027089e28d403d8894804f01ec187890900020fd4013807b1129009e51a87c10b8a26fc4ff89f90e5a03c40518a290c9a009c51489bf0ef624ac4aa85030f2e174c2eb87870f12196a013ca9b01fe120423f80270bf605241b8843d0a7503c61ef854080f70c3c519800101ce03c420e87450f7628d41be83c314660c3c07880e7083a1d143dd8a2f0dea28d41be87f301da15743ae807b14520fd4501840f0732245c4db89bb098628cc07380ed01e21574517841d061e1d1451a8399122e07a40c080fe83d328cc09981e889872614261897b09e607a2261c5051192130a1e1c08f04190c3e35e8a33061e039c07680f10aba09ec1e9800107861d1451a837d011e0da2187c3d3000215041b485fb061e0e9c1b746bd945a28cc3ea8909130628bc243c9e5090d1ae64f282fe8d6f0df42e744698622210424140a3814611a20b3c1670cde28b2358c14b08921d1a355c449087119a651684170de21a5a331c45b0c5119660b686590ae105c61b18171189915e65ae85790cb32a8c6bd41238466177c091422782a608b4113464f8782116c3f44645878e10e231fca370c4a274c4b788ac8a7328d406a8538805b0f3447d802c86c70d8c5af8adb144a00f230bc59d0b2e14da2f7cb5f1065178e1d18b528bab224c51945c5937e113c48f45b5809e144a2d9c77b09f116c644486c508190ba6516866d05d11626476877b0b1116be47d881b14711666333826a89c313843f242998b4a0a622cbccad16890da651c844906d1037606e8b5f15b628945c5416f8d6205ba2cac45b0c89130e47d84c28afb03c435b45799b2a2b7a2b8cd950da900be4d9802e8ac726cc6c04559936200ba2a4cccd14bd14de6668b2a86630cc4653400b8662002a08ec11d194914ce08e8ca68a5f0474005438b871616ca1d5c38b19450d8e1b183aa8a4b0d8c35540dd81ba0eaa1a5c5fb069501e603c8a3485270a4c51b4187830e28e228aca95112909964298a3a836f099451c40d981b206da04bc6f30de2025a27fc663147513ee50189c8864f242c193438d871a28e2109c2131459007e00f8a2c86af0d5c51c418d831a28e215dc2bb14750c664e2831887ff0bcc1ff406f860601ba277ca751475130611e878080430c14010401b803628b214dc0110535026e1c8809a897f241430b4069907201a224bc5a7124d11ce47d866081f33184198829708e6335452d8b65145e03e424b416f8d6605bc52d44a981ba1aaa24bcca71946085a247ca2f195a16f4451447d823a11ce0058ca70d650bc617887d088cb12bc24e84da889f113c5168841074e269c4d18849108e0c1c194847914521a5c517444f9472113c51c8841060e2d341ee8a9a889f112419c44439306145a097c599025d061e2248186887b01fc0104433945a260c32c43278c7e0c9a210c99b133225fa080c13b0201107e33787dc80ab0154519412f825e145220bca2d1306025a1fac3f50b562c6451443f581560cd21f6ca3505de1ff21f5ca39078e29321f0c7430c521e7c0c0881c87b328ec41d89e709b50f4605a80ab08d90ef63b68ad30edd0e36220814b0ba905060a084c686ff107c4808b5686af1174413434b856e0fd20e5ca3b0dca072c4f542ff8c860662176c3d3091d0b3e1168548853728dc00a829a857b28dc0e787ed053709bc591428993c61cc213fca3500e613fa131ca390296208a10ec4a9047a0dfc131413387a60872010c01500261b4a00fc04f0925006e0a58021003e006c22e813284d716ac4ca42658bbe1f7211dca290b561d3211bca3b082e2c040c24225895e126c3308407147508760e481d4843324f416742138d7e2b6432c421197de2fb44c785f914b101c603e807107e5078639d8a2e83bf372c44b8dcc83ab) (ReplayFast.packedGroup 6 0x23e0c8824c804b28bc4f787b4800f064c51d80a7146a001c42489c51472052c38c8401145d001e0538a35032628ec4e28007004a02ac2d38407145e16342004025814e28d40c98a3b138a28e42b580070ef2052c0968719146628bc2008307108e00940c98a3b1472052c38c80a7146a27142008307000e1f841fd83cb1699009651b81cb0172023c07f818102720e9c1bb8479072a0fcc3a68547004906560a4880e832728e40038a9b07ba0f7c2d04183816a134a053c0070241026e2018430811f14ac15140078b56064c51d8a2f032a28d42b588cd011e001c15788430aea2a1451b80b913ae2c6a003c5ab032a28d4466808f0ad628bc36f81931476001c3bc8051033628e40a58a85146e02e43a289d70606026c51a89d70dbe18943b880671176088a04dc03b089203fc03986930f9206240c181391176026c1d3824d0ed602d40538378833704b45194195832628ec54d8a3907ba0f7c1be82f90e3d04b60968a3883271de400386eb032608dc51a84cb05de03ca0c9c6eb000e1de42658a03145e2a1451b81f5146a02d4388417f8dd6280c36e4007800e1b7c51741659242384a0a6c4bd029905661be821e820f3594083414d8b2217420a3ca37057a204209acb470b3904c63208b8480bb04f402e412d88c603fa091c25b098904361ca85f4804b046c01240078bce001a083c5630af102460ce8130800f001c0288253074e20ac71d8a390122026c0a4814b0892041c710810d0d5e21e42188d71024228d400386a718c22f642548c690bde0cc46268b8b10662d1c10b800b0d661d5c66a8b65073e28dc2908e131cc637744e38d5d145e32b401585bd00de0cec53b82a51b0d043602882531472026c51d810d04a628e40288149074e20ac2ef8762821b28dc00989e5145d041e51c89d10d990246003805104a60e9c4158123000e041c0868007092e02441d38a2f025a040c51a82ef06fa0dda096c9e5074e101c07e85f7146a0df41bb412394721de451d889506062a1458c8335146a29dc5658a37016615ac4eb83950c4a14ec0a18743145e019c3e28292820f2dcc2a180b506fa041c51a410d800e28e40288253074e20ac3aa810d1472026a086c10d0d5e28dc09181cb145d048e51a812185de128a086c3a713aa02cc0b2862b16a60dcc01f8a35072a1eca085c5fb0601040e424853081fb101c2fe4091874e1de444a84c3150a2c6451a8acb072a28dc2b5844f138a023c3a687670c4a0244385867f11f60562079c37d0e41034e6ae8bd901ba15e45ae8d6504220eac36340c194720f4c19f40b794720f1c43240079472001c3c78a2e811f04f4047409b874e0524415853b1535023e09d8342800f001c1298051074e08dc0a4882b0a762a6a01dc03b007e03f2003ca3505de001a03bca3704f21c74091402582760092039c3cd1535001e003837d1469017e51d84b707a6123202ec13b07c9001e0038a03147628e42248a3515360ce41ee85ce802728ec47d82ba800f28e40038a3b0026128451a4013802628d402e82730342067403c405d946a004c3928320809b13a44a5829114fd001e51a80130e4a001c09d811b009a270402e87b9083a18741908273160a194a02ec007023628d40098725009a01744e0813b0d4e23ec02f807301fe06042318a33011e09ec13988d50e46095c126865311ba04e430e864700ee1922047ca350e4a0c8203bc285065501ce346832104f61bba02fca870519017651a82790641013651a80130e4a28dc13c8320802728e4003803f02361a9c1298051029611240c98269002628ec02685e511f6107430c8692809b052c2248007007e01343408692809b001c1028a35029628dc0608a3704f21124288401382961124003803f00261a043494013802628d410282090fb5004e353825300a2052c0c982690892001c01f811b00261a043494013809a27040094025816e0caa009c12d083a2e1c517400780e6001c0f98076800f017c09a808f1476001c00989c101a61c54517401380a21a9c129805f029a066c03985ab03e628e451a8a3704f2113412980510026017451b8279089a009202ec05d0821017e039805f03e601da02fc20500e6023c2d58a3b0d4e051c35a805f138223ec3308a2e80bf094c028819b03e628dc51a82791472094c028801300ba28dc13c80250821017602e805f07dd01ce0478a3b146a0c640398725094a28dc51d88fb0cc228ba039c08f14760c6403981350f7221642038661145d01ce51c808f14761a9c1298051040a051c0ca86b506321ee4039846108ae28cc079809b11f6198451740f394760c6451a831b04f228dc47d8661145d034e51d82bb090a2164386409b94762164028819b146a28dc25280b5094e02f404d83cd080e149c069810d0822017402f842881371984517408f947228d404780f30136128403b409b82961a9c129805100e6064c2768195146609a40c08b85145d023e51a808f094201de51a8725000e07942d586a704a61de4028831f064601dc03e82730ba20f9439188c9027a17740d7810b01a6181405a8607040a14d409a832c811f112404787a90d4e052c079805104a6064c1348007032a06042768a2f163207942d587790f221c5426e894f027a1f1c328408f81e6001c2d58779040a048403e8a3501361a9c0a5825300a2065422b84610302)) (q (ReplayFast.packedGroup 6 0x1d6c3b08757064a12b409983cd163a110a0ffc0eb1476072451a84a100ee28cc5168a29112a16ac19284ad038e0bcc0998a2f079a2c744e5878d05fe093c4c186430faa26442a681d104ee00dc16740eb947228bc1058a03145216ac03b8a35146628b43c686f50f4603ac1058a03145a1e3437a8a29089216ac37380ec81d71ae406180eb11f6190c4f283a703fd03ae51686b90faa279447d89830dea280c14c840910b203ac20b429991f6188a079c2ef01e5082e0908a3483ff0a4417789830b1e05f440288b703a20d3c23d80030822082c09381fe852f11241be80ed14ee055c0a782f6852b1e343bd861b11da13e20b0c16107c907f66ae81fc8527164c1c54077947228dc51a827906fa09fc51b84ab06fa09c403b428d8faa101c144c983090d09fe51a82fb04fd066e5168983079a10fc51789e50f1a190c243851703a21f540b3865f0f4209dc128819b0d250a165168643130614b43cd845284ef28b4291836c825f3264549889d025d06ce6568cb7145e29840d9861682e314940b84237906e08da139ca390876195211bc9ef046d096e27087ee847726f4083880c846f1f6446f85b8845726a432c42258db22e04103421d90662302108cd5d0ab10816719820484132034103c6ed137a1bfc54b81af1c66078c102c3b5034907961d0870083970e8471341c39b8a375a0dfcdc30db506d66e18dd68017002c35941af9cc613520d2ce630991065673284d4828f399426440eb81d615f208fc3cd078504360a38a3a81fb22142d840f181e228e206dc6631471036606d80d88147028c51640fb88fe28a207cc843053103b61718a3881a7193c51c40d1888e0872065c1670f61029e47681b4812b22046d740579452233411d402d812a28d401680a700ae27143758a9b079a02d42c68b7310b61832053c057012a28d44e28a9b079a21045138a2e812b0bbc079802c80d702d40534057947628e40168a9b07be0f742d6404d816a134a024c0490aa500ee0428804805b00ec517802d156a280c58c81e5146e279437589dd0fe900ee51d8b19005b28e4016845d01fd00b601d802d024228d2016ca2f005a28e402b803b14523354026859f0dd6052c38c812d146611243e4806b00761f840ca406b946e02e40378139074e151c0868376809b28bc51c89c5012a28dc29088fb1c2604846d483a717b204b46b88a33145215ac71d89f913fe38843758ddd1786149429787791b7616f44f280b900de17c45538a77016602bc0a68395007e050c2fa81a70a06112402687430c8614ec73181cb189a0a5c419814b1aba14cc035869301a20a5204ac3a7087e1d8c54287e1079a02541838401145d00b601d802d024228d2016ca2900ae1de4016859f0a0228ba016c057005a28dc0fa8a2e805b015c51486eb005a125c5178a8501f900b666a8d5d178614942978c4d06c614cc359839b10662f6402b89c5007638843758ddd145228bc24789e503ea2d9421e8e3b150a38542ac83cd121624240168e63071a0c545198d710056318453c8279007a36a45a384d701a61b1c1038d651af603ea035c36313ca2d1c1d5803d17de2fb40a28c610bf201aa04ac5f114fa1d0a035c6431169015e01d8a3b060628e41d3836f016602bc29d8a9a807728a42d5803b1476280c375823700d6032c3dc85e5095e015c51c406b80d628ba02bca35146e09e421f82ef06fa015c1e483cb0d6d01ae01d806b00fa28ec50181e5146e1bac11b8a3505de0df43d3406b807628ec3758237146a137c6dd8dab140628a40c780f919aa2f0c2928c6118d212442998833189a00f45a3821716ca35742ac84d70dae21e46b88a791472079451b84410b561de42808bd91c2a1b3c2658791040a052c7318a330d8e034c6b28dc31af6375407d839705420eb449c806b145216ac08f85d11c76232446886370e02114471983571c423892035c06b01d603b423583cd05ad01ae51d86eb046e28d450181e5146e09e451485ab0ef211d4112830706fa22a404a403b945e00ec0d78a37096621e45198983145216ac3bc86df0726180433686a30d3a18ec0df806b034a28e2035ca35119a1a7c4eb806a837f28cc51485650abe090454a87d5098e0eec45888a709fa06fa0d7ca39029602da01dc879146628a401d872d035e28e40d241af946a15ac5178a370f0a1b7c3128a290b561de4466823b13ae1d143eb847f0e1609043d586950cfe06ba0dac2410cce258201dca29147206d451a88cd0ad600ec3968a3713ae070a01dca39036a28d4542803b145d070e45d818901fd06d651c81a58892082201dca29119a1de42d5856b028600ec51b89d7047611240a58769023e0cac28c86730ce2070c0da83e30349082619c8a9b07ba1ada0f9c55503be07ca0a2cbef0bfe2fb2048c145012101ee057807a840f36ec6e186db0dda36a420c8a3481f732b45178d71146607b45ab821101f507ce36286ca80d7050c29c81b100d62c6a0f8c405068107b66b38d7b06fd078666181e11981041e6ae810683d71c341ec41e9947211741e0838c83cb28ec4f28012834b275c03386930ad2069431d824c835f1b7c3bb8625077a1c4c385409b81361d0a0d0c45d07a6052c35540c182960302081ca3b13c61faa07ec10301f9065651c8763079606520cdc0370bbd064e51d88fb08ce0a22053c3a309b1) (q (ReplayFast.packedGroup 6 0x28e4220812b146a02943ef8153045a05d437a85511406054c51b854509ca0acc01540a5945e28e451b8441146a28b451486f50f1a029450182a2814b2f0c2928c99023a05c43508cd516ca05bc5178a2d0f1a1bd451b8029001e38ec7108c5f189a00f451c84411b5228d470a8ca11452377415189ff13f202941e689091216267c54c83bf132e20f4476876f0eea01d42dd85cd01fa033c0e284d70366041c11282c11b5d02960148a39146e003c51780e5146a279441d8465014904be4be8b3680eb28b441e83a90f1a28d42c785cb14ee0d741c482df00ea09ec1a4864d035a226c44b889f031503965148a39145e28dc01489e5001e0394516858f07521e3432189e5001e110451a8307108e212457b8a7706ba1e841c483c905be01d41f0883d04f60d2444781dc81cb1194052c0a501c903f651a8e2d1c5e18dc49d896b12d2234c32b8513027e24d2072c0e501e32af440740e99026202c46240e781ce172c55e82b681cf28dc1ae83c90cf903960ab814f101d035e118827c818b28b40d381f30569023e26f808f1469027e64c81711942317c5168c4d007a06ca03bcc99178600f45a280771451023e0f089f5122901b6586824c805328cc51c844901ca00a45168a2f0186027c51d83d301da15040ab832e80b332645e18171194232b465b8c5f145a04bc5144029813e28e440d8a2f145a190c51989831452027c51d8059147200a4335866d1596197c2248ae30cde039452187a9027201b406a87450f42264412885570a7620b401b85c90d921a4a036c0291472027c51d8a4307be0f742d040299472027c40d809f14760c0c5198a2f01ca28a404f8a3900b228ec5658a2d0c86260c04783cd07ba0f7c5a6878d0f4a14ac3a289910a2e2c7402882c3103a0e9c2fd86b701ce1224014848914ba28ec1ee83df0bf61c7c1168153135a154c074822701ae1bec1568a0504a207bc07880c480530f741ef85fb01ce146c1de85b3047e11242a982ad0a7600a40f7806d068e14a41b040f18f0a105a073c7ed0aa5023e516878d0f4a14ac4c1881d0c86067c07387cf0faa250c4c8873d011d039e516878d0f4a14ac4c1819f05021f5458e89910a2d039604f80a3947228dc51d83c709de073c14d83688143165c2a4409f945228cc02c8a2f014203942e68a2d01ce030c18b8a39145228cc02c8a2f0dea028441d80e5145a173407380c307a61fe40c0844901da29a452189bf0f1a25fc501889514ee221c1c48801013e028c078409f945a02845148059146628bc2e68a390dea20ec07280e7137e1e3406183d3148625fc5018895089203b45348a77071227e44ff87f903020e3c0c4827b0c9a28b41e98a43066a21ec04f88210eea170c2e383e7081a148c0b1854a81e3084c12640e7947228b451b83f7053612741108983016e1e640678a69039e0ff417640e59452016451780a10b9a28cc0728317135a060406740e59452016451780a10b9a1bd4516878d01e216cc2d380e7145e28a402c80a10b9a0392078ca39089228bc0508a2d145228cc02c85cd10761e3407289bf01861ccc28e83d913c20a5c4fc83cd0f52240c482870d0ff210dc476852b08da1a443ba80fd0c9a09ec01540e7937e07aa072ca39089228b451986f50f1a28dc4c180cf01da03c40b3814f12fe280c13540cf945a0c9c321841701ce109a050c0a100b228bc0678b7314060fac0fa8a36819f28a402c83a7147202845658303145e1bd4516878d0892033c0fa85f1016602bc29d8a430a8210dc22c858f11d1033e51c86f5146e0a6c1e380b70a8228645018b66814336ec51c8a3300b228bc37a8a2d0f1a38ec6b88c99178605c46508525023a1a8462f89830c8602840fa81e700de27ac29088fb1bba211c42484170f42039412a861b097e2c2c1d3881d189a069c2f8803d0b1e048459f8b4d016602bc6d48cd502de2d940d98211059608ac08386d7101a033c47583d508161fe2067ce2109d6059410340a1946e28e45198a2f0dea028443483170335028651c8a37087e28a402c8a2f0dea28b43c682a30142280c1e080f10a8209aa050ce211786149464c811d02e233540b786a116ca08445148059146e04ac51983a7147210fc70a8a2f145a190c6dd86f50f1a38ec6b88ca118be02845168643130628e43c685ab0b4e168c55381f9051a0c142e587a106d2081428940a18b66313401e82a3140627fc4fc8ddd0142148c0d982cb03fe033c2958a39087e1bd4337866b14860e9441688d7099a203a067c22b037e36ec5168b0f058614a40f98208814328e421f8a2d0c8627944c186f50f1a1e942e4866f0cd619b452187a9074a235c26682890142203c3ea80370482033c0bc420988460822151c97f0f5217f2150c561031109ae1e2880e840b20b42ef41ed83da36ba0ffc107024236a20e5c50309d104be0d988f514c2051444e40eb83c6072c102407785fa04240974059947228d40758a3b00ee28cc516898303fe073c0e68a2f0c8628ec179826b02ae1e6439b853b00b21d02135c449147610bc1ee86b683ff28b4519826b130628a451a80eb147622542d581ff09420bcc24584ad145e0f3458e878d0c8628343ea809703a2145c2d9827702ce1e84224869304a200dc4e5426b946a03ac51d84a105e6017a105c65f04d507fe0758a3b039228d45198a2d03fe) (ReplayFast.packedGroup 6 0x1a4c1288034802f28e4268801701060c2c3cc40df945a1e3402687451306025c51c813901c200a42f9865d02a20b3429d825115621e8406f40e1945216ac5168745119a15ac3bc84b30172050c20b824d1086156a041ca39089228a446687f1096e0f4c01480bf0ad6020a058c3cd11f61f6a052c2f30942290c19e81d5107a23ec072408f989a317c5168dbb167236fc0e183970dfe06540f18147044a2a5c1ad82c91b963734418808f0d4a228456a81fc810728d421a846903110136058812d0162060c51c804d103638844fe8a3502b60e1c26981ab1b520c0c1d1869b1bba36ec5e18a29145a317c0b881db0016020c32f877b023202c451c8303014a0f741ef835c814b28e405889fd146a020c052830307461a6c0ad83870bd60134514877b145a197c3c9839d09de28dc3a88183114a206c26988cb0cf228bc142864301c20b4c3be82e9030210dc15582d482332f6405780b3023214ec51b8e130502148458e8a2f07321e343218829026e1bcc5b28059073e00bc0ee877d0a1a174c083868f043e1bb437f819503c6051c1128a97137a20340d3883d0bb1077651686430f1a28a43bd865f1472112441e83e103ba195c34481a8810728b451c804d103602c44fe8a3502b6134c1d18303015e02cc08c853b146e290c41e8a2f033e1e343218291061e09d440a860f01060b62026ca39009a0f741ef8b66809b02c402687f1025a2684521883d01c908762908e148017002c0edc21d066102c651c844901622a6c19c83dd16cd02c61818a39145228b40148aa70ef22dcc19a80b3015e14ec52181da809b28e402683dd07be2d9a026c04d153501461be82b310e901361818a29154e28b4028877b0cbe02c40268769145d02c651681b5005101461818a3900a20f741ef8b4c80a328e413589fd146a0e8c0ad8a2d0606290c41e81b50046014451681b5004609ac4fe8a3503ea28ba028c81b033e28bc148878d04ea014440a80b105b109ae5168029036b28a41818aa713be2dcc5324095901a06d46e58dcd106236fc450809484ab212c11ec1350479046651d83030462046211ec5970a6d058658e89e509590026470800882b70c0c422405d80ba18d40ad8160846728d44eb8ac707d1027651988df013908c61e783090cf906de0db824c844728a451a88cd0ad6210c325822314521e0c2b586e30462187c397870a846328a446685a5088a15ca0f6cd7103d907964c881e4802b2cec51a4011802200542bb422b872208f442a421d8a4a08740b842299c6a11ba112ce3308dd065671d8194835f38ec0d741bf8ae206fa10fc4d7037d05b60b686d8842f2d1c10b4213879a10ba108ca0306dd066e36f819a81bb116c06e4091812228b206cc35301b108265b2816f042101ee0a4807b0465081e51a8a29119a20dc2d5814315f501b60368a3483cb0794120420587a6166a0e3ca3513ae20fc57540a7952a029a0ddc3ed00f1034e2db814b07f628da058c2a50375020e152802a809302c4024403b8076008c517878d0dea0ebc1478a291122116c0418891038e2394102408392fe197c336866b0cde11244c488fb07ae042c2d5841d0f461edc402808501062744025880905b900ee51786f5040e034c51b8a39138200ea103ca290ef22ccc1db80ab0bc5081622d815113a200ca01dc0d3146e116c1d7828f0892054431488fb13a212ec01d401b945a006c358824283ff280c09041f980c2109a0c6c14b145a059c3bc818d026d05960c7816483e736ec26f880c83df28b44c18a3b145e190c3c6815702ce13fc3d28815106903a651689831476190c3a285ab0cd2210c2ab80e9023e067a0f5ca2f13de06440c08463103a292c3a8859483d328e41e987f109e200a20f2c63d09cd03ae0758e20836728ec0d9860883c30a6451d40eb83ca38ec0f481af1c26385c07541938966064a0e9ca3b13c623ec4df883b09b506ce57f8484835b28ec4e0847282f328d41538178833727bc321878d0e5506365348a6e82f706243224179939e192a0b2c02d1459022e3c6808a82c7223c51a4075946a222c03a413f963a074a097c95b12cd049664c8a4515522dfc21240fd945e1e34321898303a103760c084630c4d01d62b3856e8047008c51d8075150a28da052ca290b3e1dec527406587920fea011ca2f147201d401180dd146e10fc3a14023947228dc51a8615014a01942ef8023146a0e9c529406580ca28d206eca37029203741e68a850bf9037650187e1101e0f2c51c4065946e10fc1be8064814b28d413c80a481af08a406b400599322f6406e8ca1196e2f0c07e8a610a6e00145798ac10715046651d80af01661fb408c40fd81ba32845e18a29196e298429b81e10525039e0a586ac81cb28bc37a8a2d145e1e342384065946e12ac13c8a15122201942f040a3946e21b409280a2819f08fc3bd817a814b0df413f405980b228ba051c1c70e4d01d651c8075005228dc16b83cb04e20df405182fb043d028e1388799146e0b5c55e85de80eb028c5148075145a029427d8a2e814b28e40148a37001e039a03aca3900ea00a451b83c108b61fe203aca39146e11040958a35005228b4514800f145e279432180a5093a0f1c22783f514e606341f8841f0dea1e343b7876504f610843ba877f1342280c4ff864d00ea222c09782a6814b28bc4f28a370052)))) (q (q (ReplayFast.packedGroup 6 0x79c4668035079a02fc0cf804514ba28e4519845f03020ebc51488cd017e122c0cf84990522085416c80d5153a035c101850d048e097408985d2808b085445d820a806b28e450d813f0b09008600b8a39146601240068a2f145a190c514804d0b561dec3c6865f002a0ebc1418a370f0a01042f9820b0ede1bcc01a87f9079a0f741ef8a3902ae061c32f8a29119a0d2c01088bb117e090c03e825901f609343de81e4806b28e42188448806328dc51c85af07a603bc05f84b4802b28a4287868f0ba5003600b8a33001a0bcc51c8a2f146e01340f384a109160f741ef8158801b005c5198879060636a4028804d145e005c03883cd146628e422d8181006a28b43c68643146e079c51488cd010619b4335803101aa003451c83cd1452054405a8759055a074409f807e801b00541fc8cd51932005c6b98a330b822f0c62683630a4a14cc0b786d10d422d940268a39145a020c335866d00a228dc0188da9145e01c421583df07ba0f3422d8e210302317c01e81e7075e14847098dbb0b0601140068251010a1e840468087101a041c11e88c304ae07ea022ca39157a14ea00aca33075e28a46e58b41002a01141728a3f10e1021e6dd83970dfe06540f18147044a2a5c1ad8dbf06962ce44618d5d04a9020e5178a37009a28e40f38a5d00a236a400b807108560f7c1ee8a3308be11540c08a2d0f1a190c22483af061e195c5988039157a1c7c1a58a05048608e45054039807207043494071802e28cc51c845b1c42117c22a8181189a2f0c62f803d145e28b43c686430a4a0d8c2998a37009a079c22483af0b8235cc2908e131b7628a42458a430cba142c2a0849509320e4c187865719aa055c08a8c9902de0f6c35086d10906067c656802b013e2d9458e8291020e0b6410f82e1153a0aa40928239037a2cf40b9808f024e2f64038887d049101c65168643147228cc20d8b3680a300d46268bc3147228bc516878d0c8636a429283630a6628dc02681e70892005c51985c11ae614847098dbb145201441e98e210be610c466a818d19321a840b78b650da201245a08583013e041c40683970dfe06540f18147044a2a5c1ad8dbf1672357442540519472112451983af148620f421c830f02ae053c158860f07b60a440cf4049946601141b24035947228bc516878d0c8636a4514804d0b56112446680f5021200d41ef8049145e28e4516878d002e28cc224803507a638846268bc318be00f41b185250a66209410b80030c8636a423e8a37009a079c51485ab0b8235cc4668dbb038e326409a80a1073e07140438181085620740af80511472054405a874b0a7601c4156405199aa08f4083821f00a22af451940518a76020c584812714ce01f40104049809228bc516878d146e12cc3358c99103a06040434049809201441ed81810856093c01b815f04821a4c2b086c90a7a04ec2e44049947228bc00b8a33089200d41e983cd145a1e343218a37009a079c51485ab075e23340288181103a057c33687a1009209442b084af0a7614f4244804b02aa04ec58e883504320b4a043cc4d1786317c01e83630a4a14cc5168825042e11f409a80a1073e005c0e28a2f14721e345198449006a0f4c7108643146e01340f38a290b5617046b98dbb0be610c466a8167047a20743478107130225f410f80830aaa077c06485d302aa0402041ca370a42384c6dd880d072e1bfc0ca81e3028e089454b835b1b7e2ce46ae884a80a328bc51c8a2d0f1a112401a83dd0c86013451485ab119a10c40c3816704a21a3c12085090a7a01f40104035945a1e341f04017945201344668a2f146e28e43a280170b5600d404183cd07ba0f4c02887850ef6021c04c8161014e09442b088430de6155c07c875115e2083427487c90e36112c33b876e8133013451b8051145e1e140208745010e28a43bd8a3901060f4c1e680350b5602640c080ff002d02b651c844902961f22053ca370e8a1e140438a290ef616ac46680a70482046c07d81a910ce02b204cca370ea204e4578824d15ba188416d868b0d0618bc38787150edd01461818017010628bc51b804d03ce03fc51c846114ba052c22483df07ba026438f837b0346014434940ad946e1614097824c810f28a43bd85ab119a143c25c85d3027a029a041c0171535012651488cd1472090406a82a0806b005c01a4041945216ac466856701f6264c0d88538806b092c51c8049044e02b429d8a4c802f28dc0268745145e28e45148a2d0c86260c00b8a2d130628bc3218a37009a1d1451488cd147216ac04b878d006a16a43c2877b0cbe153406a841708660b0c4fd8a010aae12e4216885d0d0e1a143e287cf0c06047c05f4035947200d417981330162037a01ac04d1472054c04180df079a197200bc5ab03ce025c3c685b3002e1284179816100be122c0c883cd0a2e04645784017860601340f38a290b561d145168983012e1e342d980170c8628e401a81670dce207428983930ede27ec50080290eea20544038817033e0f3408f8123018d00d651c8449006a0f342854035809a079c51485ab0e8a28b44c180970f1a16cc00b8a390892190c466813901c200a41d7850b08620b340be802b04f600d407480fd163a0d04558849f010e14ec0b180f90082093c12681d704890466337803594721124516878d1306190c40e82770f42) (q (ReplayFast.packedGroup 6 0x5c45168da9000a28cc1d78a390b8235cc6dd8a291bba28bc0068a2f001628ec51b800514662b2403788b8801b33542c785fd0dea1e3420089f913fe01bc424884705d60a543d0821b0ef21dd42248c99001a1a840b78e2116ca1b4400b85830dda1bfc0d781e3034a089454b809f0475005e5168dcb1b9a15540ef85071142226c4be818a801b0014519828f03e2153a002ca39145200dc0058a3b000a280c51781650046078442c88570b32112437a866902961ac434b88fb13ca182c4dd84af03ea28d42fb840f0b560df406888a900c606ec1f6801b00a6067440c823f047200fc32885d1039601f41348a1d032e0d341a880e2800b00645178005001a048451a400d805a008c3c28a290ef60e9c0058a3b0dea01bc51c81f513d601144ff89f9042229dc553824f0a1a02bc1c4814d0d5e10b442f892a800b32b45178037003200b4011800b14761bd403789e511f614845e185251932047451c8ddd19aa36ec5148c4d029620cc1b186a102de2d94002803719aa2f0c2928019005a326408e8c4d06c61a845b28cad0fc6052451c814b08920e9c5178023001628ec37a806f0a4237746dd81f5025a03b40ff821101fe29dc1398a9b041238846d480af08c20dec1c185df1552384c6ae800c800b28d46d584df06fa07fc38b837507da00e4031803117b2001439182530f1a00bc00f8c610b06041c03b81f303da26f41d88dbf11e2005a006ca610019011651d88d713d500e6517878f1452167c00c802d0046002c51d86f500de279447d81f5006328e422486b1146a0df438b87a300a606ea00bc0eb002d006601b800b145a28bc0228a35003228e40058a3b006e28bc37a8a2d0f1a28a40228a3505de0df41ba85b30892190c4f288fb074e163c01a81ff0052281c3d1803b0d7213a4148881504320d2401c80488033008c00c80308093282c2084045945a1e3451d8a290082242c3358045147228ec4f286f5121628b433589830f1a104c370886100520bac40a8449016602bc35c89d101b501160118779138a0f441758400808328b43c68a3b0dea28e4514804113d628dc011843f0ef2271420089090f521dca020c849108e105a00cc00b03fe28ea007ca39001e006402280f0806f00dc5168041004600b2020c00b147628bc37a89e5008203cc51a404194760ca4430403781e628d40208a29146a01240058037009a16a40288a2e8083008c0204051946a28ec4e286610446101a026ca39087e054c116812b02ea00fc02b4049801628ec4e28a3906522cfc3d68719163e18344f28a2e808b019451c4037946e00da020c00b147626fc47d8329080228ba01bca35001628ec45c832913d628ba01ac02d145a002c51d81ff0061005e5b68703035e005c1304031801628ec514818f0ef2298c0558300804328e42248a3b02a60ca4109860c8033055c2e5880f079219f200bc1a5044a08a410e882e801b35c453c884b020e06fc37686ff035e078c0d28225152e02544de400b80161cb451c800b078e00345198231002e073c1b440179472002c00b8a35145e28b432184ef07fe058451c843f078e04ac41e82d7053e23ec4a7401794720034519800b078e0a74005800d146608c451c83c7002e073c1b44017945a01340058a3909de28a4517801714720f1c5264017831e005a006c00b0e5a003200bc1e7004500360068a39001610fc1e3804d145228b451780170dee07243ce85ab0ef602a200bca39001628bc516804d145213bc27d400d801a1cb4005400d9472002c21f83c7009a28a4516800d146a0b5c5178017004216ac3c68034802f28e400583c7001a28d4517801705ad00365168a3900160f1c0268a29001a07240188a2f0046290c1c9400d9472002c1e3800d05ae0292006ca39001613bc2278a2d02560f1c026800d004602fc5178b86801b113c51488cd147210fc1e3818f0ad61a64545815302f5002e006800b039e28e400c81490a75006654d800b801a073c51c800b0a760f743cc8037157a28ca005c04d1452003451681c9145e1e342d586f70b6600dc51987f11c4217046b98a39039e112401a8bc318be076c0b88399001633545b2839f003200bc51b85211c2636ec1b48a43107a0f84178839d12fe28d46d4877f1402041c062821f101a0e5c37f819503c6051c1128a9706b636fc59c8d5d109500de51c804d001a073c0e48a290b5628bc516878d0dee16cc2248035146e00c451a82f3045600841ee84770a76061c3cc803702ee1a4c01480cd08be0b341a280d9017900d637b848114061b9c2174031945a260c51c8a2f039e079c01083cd07ba0f4c29d81390f32038455e8028804328e451481c9145a28bc22481cf06d2290c2178309072607bc014400d947200c40068a3507be00841ee807a80632a6c010ca2f001a28d40b082f3094228dc0268a39145228b401884fb0cbe017c24583cd07ba0f7c0108159146500c6517800d146a0bcc51b8a39002e28cc05283dd07be0562010ca2d0f1a190c4c181990a2e1f5404b4017945a28e43c6864302c2260c05283cd07a6251c3ea809701fa046428b400d9472005c519853f002e28cc00682f3147212845178a37009a079c24583dd07be0562006c303001a28b4517878d0c86197c01081810cae1b0c0268a370f0a010451485ab0ef600542ec824d002e28cc18780310ea2) (ReplayFast.packedGroup 6 0x401187511472001400e892d04b22b1c06e8291107a099c1ee83b90102061a006c001000e00a451c8a2d00460df44d580b3015e14ec39b8633163a09b41458a2f0c8628c441e400b947229a45624009800e28b400280010046030c51740079472002c0028a29000e28bc2e6812d146608dc004400b953600b41ee85a08013001451987d90002008c03980ad003e21c2003ca3505f228e40a5800b145e28d444a800709420be41be80050fb2285c0048879015a0082005ca3306ce118c0ac83dd09c50026002884f13c628d451482f50afe01f44418355063d001e51a82f90942001c51a8a3906fa0f741ef85ce800f1f4c14081cd146a0df400283330b161c7a000c0010156002451a800b000202ac0038334801728ec17589c5000a28ec4f18a290b46169c20384da80130004055800705a100060008005001228ec00581d3146e28e441d89e30dd62714316876300220034081890b146601045174011800e0482005ca35000e0482004c00b145a00240068a290ef228e400883d3148604dc5174011945e0004519800b145a260c004800d14521de400287d90c8627bc09b8947079a290a005ca390342002c3968a368017002451a89d7145215ac51c8779000a000451987d9145e27bc224814b015a01cc54d802d0292026c09c83dd0bf6024c005837100ce1d4448e807480132254003c005000e28d40008a330026001c5148a39002228dc1e380090e5a003401a8a2e802728ec0308019145d00460028007146a28a42b589d700121de41008206801328b4004872d146d00260028a29000e28d44eb87790ad6081c05c8a2e800f28a42d58007002600240088001000a28e401c8024802728ec0028001013a064c37585b705ad004651c8a37078e0b5a004c0011466001c4c1800514521de45178b7b026e022c33589fb003614540044007945a00445178a29000a25e451c8a2d029611240008a3304c600cc51b8013000228cc00288df145a001c51c87d90f8603fa01cc1c9147202d41258226806728e41e38794802714543e481308023001451c8a3b02fe1bac0694007947228a40608006800300440008013036a00ca01bca3907ba0f7c01f4033945a04b2008c879145228b40008011001a022c5174011806e004a000c879000a000407a8117021e28b40cd8a2e800300e4514803b002628e40008a37006629bc1108779005a28d42b58449007e09bc00882c506bd00e60098a39000228dc05b8157005a280c1ed8a39146e0f1c0864001945200ec00988790ef228b40168a350ad612cc01e8039007e000418688ed008900e643c8039000a0804516404594ee0e240a1403f94720d742c38a69157900e601d803d074600e201eca3513ae0014514801310f21de451687f10ad628e42248ad3119a20dc34f8a9f13f6280410383f9028621bc281822f111218e41af86c505ce1be439f817912fa08cc487825e8077004c01bca39005a0be41be803707ba0afc3fc4039946a275c0098005145209341f388870f8a0c44374403785f2056200ec7fb0009004e0028a3b14521de4375803914761bac00289e3147207fc0098a370cca007401b8a2d007628ec37581ff003a00dc516800513c6004c51b8a390b6e039a01dc10b02ba0f2c3564039946a040c1e6890b121204b452188ed145a003409b8a2e806f28a43bc805b0c0202ac2f1401d800a28ec0ff8a2900d60ae451d8005147222f400e8265079a23ec12780a2805f0e5c017403594860e4a019ca39078e29a41fd402f8dfe0d6c019402d94720f7c2a040099466260c51786430f1a1b7c11a802f14020022012ca2f035a28b42598a331306190c3c686df004a00b404e88df16f61f644f785af109a090454a81410f161caa019ca97032a08940a381e280632cf42e08b38805f28cc12d87e4805b28cc46f8a2d130628bc1008b7b13d2190c1b58a95082e15ec54881b6804f012c29d4017945a28bc3c6864313de197445583cd146202ec082400f97020c740e1400d801e28d4006400f945a003c0028a35106e28a4466856b1156005c3bc85ab0285005e51c8a29146a15ac0028153149a02dc18b83cd002d003e5b98a351472003c0b4816b16c5008651980051472009c030841503f1007e0028a3311be1f645c281b90281006e0028a3311be1f64514814100ba157c54a4019800a28ec4f18a2906b225e4203400d947627140064017846628da007ca3b000a28e438c8b1f020500360028a3b13c622e4010400b800a28cc3ec8a2902860ecc02e4005801a005c01a8023001628ec0ff8a2f13ca1bd444c8a39000a28cc0078463008e0ebc14181f511f61c5c03c8055050e013c51484490296067409380cf01ee178c0858abb041e1e34048401781e60032007c00d09be28e40028a330b8235cc0058a3b1b762f0c5148a2d18be05c40ed81ff007638840078cd5006a326401186a102de148447d8b650da228bc4f286f50c861e340fa81e10c161c5c4bf8dab0cde197c335866d0b06313420e803d1bba178c1be83ed00c62af405788c3047a041c0f989bd07621bfc0d78261034a089454b8e131236177c50d8032801f03cc006c005146604b451a800b001a28bc00b8005001e28ca00bca3b0dea27940f381850045003651a800b147628dc0068a2f03cd003651a800b147628dc4df88fb0a42384c5e18c5f03b6))) (q (ReplayFast.packedGroup 4 0xc0038005115628bc5bd89ef11b6005a006c0071472000c0008029159228b40028205145e030c008400b9472000c0a9400994761bd44f28841140606ca003c0010045000e001800103d1000e0008023000623ec0038029001600040118009146a079c517400b806e290c41e80e4801300040148009147200b401188fb02b20f74521883d01c9000e1818002801300b40054003800a0004003802914720ea40048a2d004628bc4f786430f1a004c0038a2d145e1e34321800513de2dec0068da9146a28a40008029147229bc0048e210046004422483e1078e384c00c8bd90252000401485c119aa2f0c2928c99023a05c43508b6502de07146b98059059600142dd810702da28e45168a29004611244128145000632b45178c5f0a420604065800f145a1e343218a290ef60052007cc4d022200c4007802f0d5207f42ea8af2802729dc1b780b3015e14ec5218369107a28c4187829105160a9416c4011946a28a44668a2d145e1e34321800513de2dec00080291472008c0098751089200441e688fd0f5220f43fc81eb1462195c2ca87f70d76076401584cf04f621dc27a40118002008c3a883a9147200444a782d3039e009c41e4019945200143c985ed11c6147c2f48581145d004e51a8005106e28a446680010046043c08b806c8023) (q (ReplayFast.packedGroup 3 0x1400081211469001e0048007000a1cca000c0070002074a004cb190001000e0018009163228ea004c00900060e143184009801e0034004800f001a002c375818513ca28ba005c003001e00340058010801328dc0048a2e802304ac2208a03145e1bd44f28613090a0f342578a7b0112004422083cd0f3210ba008c04303ed003e58c8002801b28d41778003146a0e04318400b8016000c1838841146a0e04318400b94762c64001c005000e00043998a2e8003000c1818337145a03cc58c8001000e00140058069039228e405a8227001a22ac5178b7b04a60b1a005c0f3146900060018337000200a400584f7145a) (ReplayFast.packedGroup 0 0x62ad400040039472000a000ca2f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000001000080000000000000004000000088024000060200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000001000080000000000000004000000088024000060200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000001000080000000000000004000000088024000060200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 54, 74, 77, 87, 91, 122, 187, 204, 231, 234] 0x48000001000080000000000000004000000088024000060200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
