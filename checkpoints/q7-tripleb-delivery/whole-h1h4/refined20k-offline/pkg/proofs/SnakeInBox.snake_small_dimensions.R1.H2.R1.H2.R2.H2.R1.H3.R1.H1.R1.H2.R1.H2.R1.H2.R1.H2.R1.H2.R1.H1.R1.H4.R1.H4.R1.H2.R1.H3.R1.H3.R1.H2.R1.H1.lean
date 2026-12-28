import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a6ed2a4)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xce19431823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e234467851)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1141f5)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c631461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1922a444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd219431825) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x13e2744d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4e891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1606b9296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744681d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1816fb2a8)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f470881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d432855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1422741081d)) (.fork (leaf 0x1722d459835) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x14624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133836))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc54839) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17def42a6)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x13623c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104177) (leaf 0x129822))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e638c59873)) (.fork (leaf 0x1662ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12e25449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc59897) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1578fe)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33847) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2544681d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x20220438841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x6604c)) (.fork (leaf 0x1622bc568a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2744c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3a472865)) (.fork (leaf 0x1722844c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xde1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744a88d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021f43683d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x20238460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be33c6588f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a62cc49883) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17a2ec1e83b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2bb)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110a1f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b435865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x153876)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235464859)) (.fork (leaf 0x13623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456891) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2c45782f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629c51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53897) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e81d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5b036)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1171a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15587a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619c31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422644a889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d21c434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x102a03) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x123816))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16626c49883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1722d41c835)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b7)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b23544a855)) (.fork (leaf 0xf21dc39867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x130830))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc52835) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x154878)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ca38c52865)) (.fork (leaf 0x13225c4a889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19626c45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de344678cb)) (.fork (leaf 0xda1942682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1b434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c63847)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1822844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722d4598a5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x6b056)) (.fork (leaf 0x1622bc56891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xda1a432863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239452865)) (.fork (leaf 0x1b22e44c889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69893)) (.fork (leaf 0xea1cc32835) (leaf 0x12781e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744a81d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a2644a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba15426845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bf)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19631461883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10e1ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x15226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc48831) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17aeee2a4)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61cc29833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161f5)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2844f81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12620c09803)) (.fork (leaf 0x1822c456891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2e45b897) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da39462865)) (.fork (leaf 0x13e2744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x181efc2a8)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3a472865)) (.fork (leaf 0x1b22644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63746d89b)) (.fork (leaf 0x13a2444688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a26c4681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023e470881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b5)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ea1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1c22844e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2d459835) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x118a2f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce394718c3)) (.fork (leaf 0x115195) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e6f52a6)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be3746d85b)) (.fork (leaf 0x19623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x106a0b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x131832))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18bf102ae)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1762744d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xee1bc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10616f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10915f) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239462865)) (.fork (leaf 0x1b22844c889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15a2744680d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x104151) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bd)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d452895) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c457891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1538f6)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4d897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x19623445883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4b837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea39462865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45588d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4e821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce19c31827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c841) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5d03a)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846e8d9)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1558fa)) (leaf 0x1762cc5589b)) (.fork (leaf 0xe619c31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1131c5)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c63897)) (.fork (leaf 0x104a07) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0x123896))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b9)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d434865) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0x13224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1548f8)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644b889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1962ac45883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e43b859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18ff1862e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462855)) (.fork (leaf 0xea1942a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c63847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1c22844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c23827) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x18622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd219431845) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc59833) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1a433847) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3b85f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x63e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3544a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b435865) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1181ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x19226444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc31853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1101a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce19431843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1101b9) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(finish h)⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0e49487a30c5a176a180c79d16e50bfe0d48552812f025c5b2860716d909f615a827c85fb0fec25642fb92b605744b042f996ca2c5c3ec42f796e61e545758ace85eb0a1c0f2827885e72dcc56a8c4115a10bbe20782eb8a7e1412172c54116462d92166c96b05990b4e1e483af05a30da41b58178859f059c4a382cd92de0632165c75f16de103c26e84b085932d9429f80950465047608d811d03050b1e5ea87be858b2bf4575850a8587241c485817e857f2d9411e8bbd0471059e5b5894302ce251a15bc1f305570d841ae817885530d9c1b2817885470cf41a18182853f40bc81f4113822639aa14ec1131cd10a6e0898e668533044c73242958226398a0d6c1ad1b010a3e0d68d7e84db06b46be4265835a35ea130c1ad1af106d60da8d7284bf06d46b8425b836a35ba12ac1b51ad9094e0da8d6a837706ec6aa42518376354a126c1bb1aa1092e0dd8d4e847f06ec6a6422d80163512115c1cd19dd08a60e68cec844f07346754225839a33a2111c0dd199907160e28cbc843b071465d41c7838e32ba0e8c1c7195906e664f81d103723242101c1d1191907fe57585ed0f7d07f64848b6c83e70f041d741e98eca300c3b141df89b22dba0eac7690db21cda0e7c6ad0d5e2dfa027c04f02f104460888b628227397c0008e60804f2d8c0868027022506ce0d9873880532da418c80290641072639b8bfd0e69070e6628cc7011b17bc0468b6a838318145b641bb9a92067c6a541b59ace35a40b1c6f916ca058c5b741b19aae2edc6ac41af9b061c646c241ad9aea068c6bb40f79a6a34cc5d88d0881bf347407b8d1e8017002c6978d1d1a3e03fc00581bd039a34bc06f8cdf19de340400581cd01ba34bc06f8d311a2a345c6848cfd19da075466e40ff99e62ebc67a40df9a3e347466a8ba119ad002e0ef80df039a33c40de8ce30392334c0e28cc301fe06bc0d881b5037606b4005903d2076314a005c00b18c106b60d68c6e8377070463c41b58376321a0d8c1b5192d06be0d78ca681ff070c65a40df839a06f406e81c5038e34146838cf319ea33bc66f8ce119aa335c6678cbd195e03fc0dc81b1191e32446458c7f01be31f207fcc9f1932326c07f81ce83bf07340de80dd1a32346c68481d31a0233bc67081d5999a33145cd8cc683a734246798ba919e907460e88c7b032a31f20e8c1b118fd073e3428b62839b33940d08ce6837b03740e48cd081bb07340e781bd037206c46508ca31936323c6488c8b18fe037463e41cf838e32c20e6c1c5197d07260e481c7038632ca0e4c1c51981071e65480031955071665b81991971070e0d781bd194906be0da81af192906d60dd81b5190906ee0e081bb18ed07060e081c3207640e462841c38016317a0e0c1ad18d906f60d781b9192506be0da81af190506d60dd81b518e906ee0dd81bd207240dc62741bd801631720ddc1ad18d506e60d781b1190106be0da81af18e506d60da81b9206e40d462641b98016316a0dac1ad18d106c60d78c71036206d48199031189106d60058c56836306b463241af835e06c481a9033189506c60058c58835f319c0d6cb5f18c5002e5ad8c54801300245fd800a835700245fc800a835300245fb800a834f00245fa800a834b00245f4800a800f00245ed800a800b00145c78006834700145c68006834300145c58006800700145c48006800300045c38002833f00045c28002833300045c18002832b00045c08002831b2d845ae8b7a83072d7c5ad8b7882ff2d745b08b7682f32d6c5af8b7482ef2d3400541759692002a0b9cb47001505c659f800a82df2cec005416d952e002a0b5c9e9001505a645f800682cf22ec00341659172001a0aec8b5000d0566459800682af22c400341559102000a0a6c87b0005052643b800a828b21d400541438e16001a09fc707000d04f6381800682771c0400341398d96000a09bc6c9000504d6363800282671b1400141318d86000a095c6c10005049e30e8006824b186c00341238c32001a08fc617000d046630a8006822b184c003410f8c22001a082c60f000d0406306800681f3171400340f18b82001a077c5bd000d03b62dd800681d716e400340e98b6a001a073c5b3000d03962c7800281c7162c00140e18b0e000a06fc585000503762c18002817f001c2c080048177001c2bf80048157001c2be80048153001c2bd8004814f001c2bc8004814b001c2bb80048147000c2ba80008143000c2b98000813f000c2b88000813b000c2b780008137000c2b680008133000c2b58000811f158c004408b8ab2002203dc54d001101de276800880eb0fcc0044073860e0012038c305000901be180800480db0bfc002406b85fa0012034c2fb0009019e169800080cb0b440004063859a0002030c2cb0001017e162800880bb05e4002405b82e6001202cc1710009014e0b6800480a305ac002404f827e0002026c0ab0009012e05480048093029c0024047814a0012022c0a10009010e04f800480730274002403181320012016c073000100ae035800480530194002402780be0012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2d92003c00710f10e261c48b6a8abf000444441a983522c9a2aec1ab0ab515660d0861e8aaf25745b6455592ca2db22a9c94516d5154600082d487f3251c5b5419f8006171a0a0c19f02810e1e1c38b6a87230e445b541a5834a0fe21c7c38f16d5153e0d187108a9b066403c431986322da22a5c195005d11fe23f8b6e88fb11f45b7447b88f62dba0bdc1a302f512be2578b70895312a45b8454989562dc22a3c19f0d9908de11b8b64847308e45b24235846a2d9211dc23b16c915061908b68863f0c7c5b4431b86362da229ec4b116e114de0d58b448a3f25845b6451792b62db2288cad116e5142656a8b728a0f00245a74503959a2dca27fcad716e513f65698b7289f32b3c5b9410d821a2d8a27bc50716e513d634b8b6289e706642ed44f18d362d8a272c69116c5093634c8b62844f1a4c5b141c78d2a2d8a07fc0090ac901060208b68816f093405b8d3d01ee34cc69a8d3f0d4e2d8c68f8d231a1a071c67980cd19e902de27282271a3e347407f82271a3a139405b81c71a1e33dc1128499038608740e884bf040632245c98c8a81ff342468680ff038d02de67980b719e913be0eb82af04fd0fae79183eb1e4913b606480c502f113ae6da87711b6d101e2038178897f12fc64e4227844e349a19ac335200513a619a900089cb089c69441c38386332224cc49919b100f65b4803d00560c6a21ac24504862da40c182e3086a0c82270c2171772086a26fce070fde382226ecf2312e23c92036cb69063201b418d44d59c8a06f472144cf9c2a385c7038e091bf62f5c6f944cb8fb22d92264c4dd16dd130e0b0847c88f32da418ec32117220c721cdc2d10a1d0d6e5b8841305f3136c25342eb85ce14bc22542bb92da25a45bf42b392122434116c2eb16e508a61718487089d088e5b282410475074e0c4828504f507365b2860305f106f615982bb16ca21b45b141bb83f207dc0bc41b586b62dca0d8c18904e906b61cd897116d503d620184bb0895037e23c8b6e81bb06542c8400b8362130c0d681b5038a35940dd82290446002c06e81bd039a35146998d4719e6074c06f8cf51a6a192466340df999a338406f8cf519e634d46998cd519ae03d433f8b6281bf33bc66e8ced1a06345406f8d2a8447088c67e822d01ee3442114c22d01ee08a468a8d2d0016351a261c1af1b1d06c66d08d9f098606c46c844c3838a358412f828f04a306bc6c641c584a2130c1138d2d038a08a468b44c39a86089c6938d1d1a3e350469a8bb31a65089e0e28d131a22074c0e3c1b919f107160dc822319fd06e611384c3099207140e384bf037113260e18cca8987126466d44bf993216c464d44ad9ca2001c72943e79d160014746436586ca2d8c7ae83e71ebd0d967ae83651ebd12967e983f51fa90cd619a8fff0a3e3ff219ac33516e5128680f81ab204108ae8138009205108a61118d03045612640de8cde844708a425081c30445128624c8cdc89372db473e88ad1cfd08ce1198b648933335404b8cd6892b34cc69a86bb0d6a0632248c5970ce512360c681a10305120620282df08a911de2cc873888e7147c54f850c88e3000416e82d488db179c3df446b8c46165c2c84467922e178c2ed44658d0219da231c6210c4605fa1aac35516d1117e7d9848d1f6903e63af813b01f2063222ecb63022a0494349413b8eb604ec3af444986ae0d340c1443f90ce1bc43ad440d96ca056c206443d96e62b3461d8ad4847b08f45b2443b96e21364258443996c61a5408284378d42063221acb690482090c1238183069210945be407383b2076c0bc405b96d20c840148453089601cc02d8182885f01a40c1442b896e13045be4429823a060c01d80f2884f07b40cd82af04e510965b484b706960c82211c1db00f1108605a8b62883f121c2448182883702e405e81788833106c20c8178883b2dac4a38c2f129104165b18695020a1a4220bc2a3063510564a18b6a881b090c11d4053846608e4029840b848a060a1fbc9851312063210ac215173208621fac4bf16e10fce2548b7087e3102425443ef8d7a1afc5bf405180a2060a19acffd1ffe0cd45768b6a87db1d8c5ff876087d726044bd818c87d314bc1c443e392be2db21e1cdbb1ba10ed670382491c110ea64eb89b4874f2594603895e874b2dc420784d907150e8e4a58b6a860b100c182413192ca30244b1412b826204aa1c6cb71094e2fb4255438b894e2dc20d3cfe7034e3fa21bfcbd104e9045e08b8b62862b210c18a437995a230b456b41c187622f941d64097812e07045b143779de63c221bacf6b034a3db21b7d00906dd0dc62018506865f0cbc809436f865e40421b2c9e116d90d6e2868bcf0a090d1e1a3869686b309dc5e68272868f2ffc34c413f8e6604fc39843458c42176a1a1c89f12c50cee290850886731dac3b78b7e866f3ecc2458fb4866b3ff42988ffe86672a4c253433191e2300c477432fa01a06a4807432b86562d8a194cb630b5e0ca2196c7a70f4a05fa195c69118161a4a194cb6310be189434843278f461e840bf4325914a05fa191cb6d139e258a18bc1f104e504ae0958730862b213c0f2827486271d6c60e875c862319cc6058670861f04940c6430d8e623074397430b960e2c3c5bf4309914a239a182cb7303ba0c12183cb6d12c630fc4ae42cf859e2daa182c51d0a15)) (q (ReplayFast.packedGroup 6 0xba47374483890a120a358c555022a145a357c6cf0a8d1a463f386908d5b16bc5b1469b88ba0fe234cc7690eca1d7438c83328d2f05240b88b7e8d2b151c0bf4693831a0b3444f89668d231fb45bf468d9e363cc2076c19304e5039e07680e7044d1a2e5b6889f0aaa05a447846878d0e0b3428f4317855e0c5a344c89f11e11a1e5b68c090bf6199a342c3c5075d03be39880ef0e6d1a0e60987328d033e547d58fbc835b06b40c1448389062df233fc7eb031919f61578b628cf71c4c38b817e8ce337946fd45ef8bde2dc2337c5e509e519265b884db0c910c3e5b68b630c06147c17d830f09e9198e5b189db0cc5199e5b682cd031a227c2aa466396c6180c2d784e48cb71784279465789e2301c0e3464d8a4213da320c64116e1192e2ff84f28c932dc40c9838a8c83064c271838a8c6b0a0c15082788c47210c30b4621920223f45bf461f907a17d441a461d96d2131401f8318847308dc5dd82388c3707c42ed4619907a185e38a88348c2b132426c88e688cb178c232856e8c2717dc34f869c8c231c8438f817e8c1f1c8c254460d830a05e2305c88d1132157a304ca850ede1d7a303c2ad04fd181647388eb02b203e22fac71d0e3605fa1ffc40107fe05e218dc31b17be0c7a2f9c5e90d3e19da2f8c4bb0bdd14c6298851b09f9176e06085da8bdf12a45e2853c880f101420345e785b615422efc0890711177628d850e8bb70ab4145817d04fd176625d83f08baf00d40cb854a8bab27dc4fc817e8ba727dc452855e8b172da44df83d516d50ba61748b688b073bdc780458189762dc41fd843a85333dfc7a982988aff3ca479e457d9dfa3c622bdcefd1e2515e676a8eea8aef3aac75f44ad9d563b1224dc4ad093515d67068e228ae73834714457184a637da26acde11bed12fe6f08dfc835f06bc6e8405780ae36b2252cd951b59128602b8da6891b36546d343e787ce160c79543e7852a160478a4295852a15fc77f429584aa15f47764255843a15ec76b421d843a1354760421d87ce087412a82951ce90f9e1f38eac843b0d5c10e85791c750d5e1a685771c490d3613085751c1d098612985731bf1094e12985711bc5094e0d784bf1ba506be04082611b79020602b82531b51015e11f81af1b2d00be0ca8057005d01e60cc80b9010207bc03c434586ae23e4481834d09190cd649185e103321e5c2ff8344837306e42c541d18372348c0e884a51a7508fe0dc823f094234920d3c1a70669161e0d38586895712ac2c345d19f623f0a2e7cfaf1f8517367d88fc08b973ebc7e045c99f0e3e6a2e3cf871f3117167a4829c8b873c7c79b45c19e423cd22dfcf1f1e6916f67798f0a8b773b2c77045b99d9a3b822dbcecd1dc516d61368eb6822738bc08945b39c62044a2cece051c31164e7018e188b23381470d458f9bb237b2005c00b1b9116360058dc68b17348c11f41b98b1606e467d458b99ee343a115d01704550a3e80a822a84bf405c80d4251a02a406a05bc0b71b61080e05b8dae801702dc0058db2838b080c6cc40b78b160944147825f016e07146b1458b840636722c4c2031b3508ae80c822a865f402c19743359ff60cd22c3cff9066913a67fb84e88b0b3fd427441a79fa2069a255cfcf034d12667e584aa86eb3f1c24c429d9eb60a7214dcf5905350d967ab837506ca3d921bac3751ee5160e78885819df615fe774857d9da615ee75e84d587ce3aa2136ce7b04d9099673c826484b739dc12d449b9ce609521f3c29509aa0f9c738849b1d010f9e1f38e8e89ab3a6474d41139c82044a125ce3f0495089671e8224895b38e410e42958af20a542568e3709aa391a256c4ad1ca915e671085779c1615d66fa85739bbe15c66e784bf9b7209866d28253835e364a11fcd3903a106be25281af04c2094c6ad8d37047d06be0d78d86894b3484250ccf71a15070e64581c2853f32240e1422b853e08ac2509024845708ac816429f853e12942509022894b08ac81541a7834e3f942528fda834f069c7f744ab89563f8c2528fd88957069c7f6449989323f842528fd68933069c7f5429d853a0d947b4429d86ea3dda14dc29b06ca3d9a14dc3751ee90a6614c83651ec50a661ba8f7084db09b414c849b1d110a661f38e9684db3a64751426584ca09b424d8e8684db0f9c74a42659d323a8212dc25b04ca126c742426587ce3a4a12dce991d3d095612a825b09363a0a12dc3e71d21095674c8e9c8227044c12a84d51c9d09562568e5c84970a7412584d51c99092e2568e5a844b0a6c11284d51c9508962568e58843b0a6410e84d51c9108762568e568407080c13680b71abe096a101c1af1b1507460e8826504aa092c6ae41d1835e36220e1c2250932070c10e81d1040612fa217cfdd09923f7a190c9dd16d90b560008b69064200a421782d480a7014c5b2404f96e212ac258819d009d108e0cc8095084511de3b68476815f0664057809500f1119e0cc846683db032c0f682af033609fa235c19508d515be0cc834486070664181456d96e62ba44fb8ace85df0bbc5b944a7894e2dc22b5c675180a19ea2adc275178609e20d5c3c7035613042ad400990de002454889e3169d142e2858b7285f70bec5b640ad834202b22b4c50b16e514162828b728a1b14345b9447588ea2dba2b3c7e116c915963ee8b648ac71f7c5b245618fb6) (q (ReplayFast.packedGroup 6 0x10642a8487596da20cc28f871f16e521ce5738b7290e32dc42ae84af16fa13445b7486d8c66216c3ce86228d970ae415286f50d9521ae1fd8b6e8e3f1c7c432c40f16dd04c60988b6c90c710445b7485196e2211e25d84a8908b2cd44da470388221c0a420cf45053520ee2d7875a90730a241408b7c906f1544456855690672db44848b170a3d20c60688178905f166c18c482d92122dca415c0c101e520a63b6876090470abc15f46cb8aba1b2a3b2c0f101d21d92357c6e70d5d085e14382168fdb17943f6482187c20ee2063c0cf0a99030e06180c702f1207e1ba85c6901b3a9c7574039901a2db426e8b6a806300c401c8216903b3cb440dc7811e820d9211cc02100322d9420580930471205e11c8b648093011c0268216808b011402482169023008400c8b65055e014a407c67717fa19e2377c76d0ddd1fde04b86030fed2036791839f1e4904a669a8d3302521d445b1453795ee14da405c33716dd0d5676783551da10d467688ecf06a22da2402cecf17c63b422bfc57f0531200e2d788ea8d13273c344480196c6275c272456593ae26f44da45638ac6305c2b2466f8c5a17843c587ec85870b0c33747ff96ca37c426f8dfb1c211a0624c877f0d011c3e575870e8ffb1c3c5b5440b8486102a3fbc0ad048a2d923fac35f0a42143a035c47500d611f23f9c7690dd61d8a285cb730a7e077428546c196ca13d4360830e8fdf246448e817e8fdb247430084f28fc7067400680350fc51f9e01a83188deb12e437a44cf9c2e133c6f88dfa8fcb09ec5d28272868f0d1c5b147e382f2106c2a547e18b5a1c5c3efc59701b91f760dc86c30319123e2478b7c8fb7162c18f446b8e2e11aa3b5ce070ed6382220bcb690976105a3e0c7c10fb312ec5b447d78efe3e523e9c5e903191f465b784db08e905660ac83308f9f025c28b47c78bc6223c0bf47c590ba132a3e0cb69063600ec21a4417882e2da218ec2e901ea2da2037c06f00e20c723decb6905ce016a3ddcb6504762e7c11b47b99d763b6c75385768c9718e432547b796e61adc5b6891b09f91bb642c86ec886f1a7c21b47b596d20b9c25d831880b3084c02c82168f672da417085408f5f16bc0e347ad90be18622a4ca790a910dc65b9851b06e11eae25d82ea8f53147437b479f85561a123a0c1a303191cfe5b58aeb0e2117165b5870d0aa50dd639f85c485331d0439f8298853f0a7c1ba43658e7e0d922c4c42f0b11126e242849a84b7121412d434d885e070c1a68e2884cb121413245b5890a16d2101c42f0405071621781c480af070c2178056816f10bc05b42958386121421782951e2508762178485038608722b8c42f038615c2130c42f0386098212ac1c3085e121412a8eea8943070c21784a086af10bc0e183568f33070c217834d1c4506be21781c3035d020621781c3010108fe21781c3047d03de21781c301ed094e21781c304a637f22c7c00b0b1d12ae14f84aa834f0a7c0d34587853e161a24cc29f093117263a085c88b8f1d042e3429b8e7e0a6a14ec73f1e960a723c0c7411f051dfe3a08f848efb18ac317817e8583150c26b83e5058203fa0a0c15f02811dee0b0823a8ef32dc425d82750952033c06884068eef0fec5b74775833606740bc4773876a38523b8cb630152168c21c475d88ee16643b6875c8ed71fec3fb818c8ecf1ce43aecc150e651d6676783451da11c3e4de870e8eaf2dac044852f070d1d565b9879d162e140a3a9c5fb07c5156e143855a8ea334d43538d328e9f33cc3148cf48437054c36f821a8e9b064c156827a8e4b3ecc3928fb48e970abc05982788e93070c217808109d60f0a3a3c4c503121d162548bf10a911d0e46489cf13690e161748385011a1052364c6c916d91cf60428245043506de0a8803f099a06da395c32f0b0a0dbc39e458d8642273c0e0400b885e16343a18da303961cac00547438406002a0e5c1cb1b211d065b88f7908123dea217cd5702a6356214fc42f16e1070e0e1859b053d1cfe7a783d51e991cf680e822a8e57071405b472989b211d2393c0c10d0900ce0c380328e4b29cc538818c8e4718f42d480dc8e4318e431e817e8e3f2c5c591850c82b305a40ac8554806700cc2a544f589ea03a4272471d8d461a945bf471196d60ba4387c5ed08291c3660283a28e1705a40b285528e132d8c0c685a508711c1e26d84b28adf17f42b7470583260ad41ac470385e215421eac70307aa2da2381c9c716d500de01b854a8d572d8c301832a8d531aac3548b7e8d371b8434d47018516062413b46ff96e2062437ec4bd09511bee3b486eb0ec91be63b486eb03d11bde29f850e80f3025403c46f5896a2df2076c2ad01d91bce0878123044d1bbe3b4818c8d17145c3458555022a0632376c76b0ebd1ba604b82328dcb2db458b86030a2d1b8e7de8fbf066e3e747d346e18232040411341d19f4e3ee20dcce070fe2382207bc1b901ee074236eceaf1d851b5e36c86cf909607fa366cfb314e63ed20e5cdb5039636da365c48308a50e9e1d38b6c8d9325bc2fc851e8d8f094414745679bba37920a1cb650dd6159c0a187628d8b147428746c39c0e1fcc70443f79e460fdc792411f824e047c1fc46c18ac604f426546bf8576155235ec1e103c605e235cc8eb186223b235bc54516dd1a1e3438b6c8d670b7c0bc44859cda) (ReplayFast.packedGroup 6 0x1f1c20e4345868a0cc21dfc3db077e0ec245fc18b030a0b4245ec28503ca06c20d2c2e905ce1c3a096c12d069e0692114c2e304522ee422943c7877a0f1a224cecf08923b4245dc2251c22389a45ccecf04d63b4245bc81b1f2122d645a85028e1f1c3c5b540478712011c1c842258bbe089224dc5df0935092e2ef824a8b67177c2d941138bbe044a10ec5df043909562ef8254916b309c27f45658c4e15923ecc7d916e122ce4d980d3075d152e06480550a9522c606585450cc522be4eb8604915b0794143859c91572dcc57589090a2122a60a7848908a1229e26e8f0e8acf385426784df0acd228e5b9879d16622c4427e48a18a5e084a204c40916e120a62d38828913b2dc42628189095122663a68ba501d9225e5b6889f12d604c244ac5af10be04ea449cecf12063b42448c3b51c21198e331886716c5146628c855c9113169c48188e8910f005c00882d0910b116c3dd46c98d92199a441c5a70eda1d7a440c8cf01f11f4e3e98b6a90ff2cd43c987ac90fb0214079487b8eda16543b3487984860862272c5ff09c91f4e3e982ce8e172dac4b5870a8e531ca45b746d58136027c38986d50de22152408c09310210906123824116f921d65b2824302b61eea438c7950f2e05fa435c6d90fd21da42a74679837a216c17a45f38cf22ff42f945df9c6a213c71940b78bbe02dc4318daa816f02dc6e148639b6a36dc5e48da290ab175434a483786be1a1241ac28501960624277483183b2104c0a0482381120a4c1098bcb04211b0630186c09033180c27a42ed85da15423f6cb6909760b7418c47b78e820bc44734305860a2dca31bc6370c7605fa279c5e309e5155e5b685171872155a056c32113b60eb40658b62808b060c205808700630114024803101591e060c9827e8eff2da41e082e700511dde060828b04ed0dfe0de82af0d5a1d7a13bc37f04ed0f2e1fc83cb16d1181e0eb86068ee3189441a47478ed21b6c39b4741915a2db2386c92516d91c2e44985c4878f0f1c5be46cb850e030413a46798bd21a7c33c46758822104c2c0464b96c6276c355464381961c12314ce0704ae38221c7cb6b071e2e741c8459d84ea2eac13d41a995e606a22c8c59d0b22381c7048dff1be62f5c6f841198cea046433945f1850e079413f45e58a662b9c28545c996e613e461584fe8b8f2d8c68e874f01ed0dd61ba85c8853b0a742e4425b853a171a112c22504b5080e1018dc28bbf02dc6e245c98efe17221b2c77f1f2d09b61b28f291e850996132848504da3ae22e9c2651d6916a61328eb286cb0d943c0429b9e8e0a6a2c0c0cf106106ce2cd81b28a8b03343148b6289872db4591854516c912c6066864316c50b0e04f82c2894b0a1c35e8278891f0a1c06081930c0d11ae48285e50c95117e5b5852f0bbd0c76447831c873f14fc3db439d814e1dc20dbc293036d0e5e5b88a930eee14f21c0c74716e1071e31288550d46071a1bec9210ba50dee2f88b7086e71324258431b96de14fc261406f80de2da2181c5a908d509ae47c844912061d020b4cfb31f6a117c2474033817a00ca0b2c16516d605a4386870a84cf0c6c5b4425d8b022dc20d0c1e70e322064139408f8b121292045c5e30c020c0a03bc78b0fd901364118b64805b00b41908b6d06f60dcc03b802d009a2db203bc9cf0765013606589db16c5012e57584fc805b0e041cf8397073a011c0268043005a012c024807706e60e041bd837d0116099c135877916d1022e0638b6d16e2022c1d7825d16e20ee404781a107f62dba12ecb7309ee103c5b74077809600b45b88b6d0702011c021837304ba24245b984f7018e1064068807684bb00b41c0804b16e22db41be837b073e011c026804306e61b2c09888ad16da031c12e860316c6032c13f87750aa2218a365c02d009a010c365471f962e13f237ac411082605e21f9c79309f106865b88b6d03421dd42a888ad0aaa04c45b28b6f05421adc11b846f0a7a10ac5b441a1837a09d43198b350f26188a045c90512122dcc27b80c7083203441d74077833a09fa025c077005a2dc45b6837d06f60e041cf8047009a010c02583730342022c12e80cb10420ebc48286cb0262180c30088ad114a045c5b785b107f613dc2a8871f07e626c44d788c904e60c9c5ec86f48e3f2dc42a8864907e609cc199885b0c22181237ac85b0c2220d2365c2bf16dd097641b871e811701dc1cb839d16de097415282b916e20fec5b884a90716022c2688b7c80ef00b45b8837b07020e7c1cb839d008e0134021837300ee2db45b18603005a0e5c1ce804d00861b2c37a8b6e80ef20dc5b2871f16de1bd403b483796da20cc43a8b7309ee2414063841901a20eba38fc2bf16dd1bd61fd8b708d972d9403b82bf16dd0fce3ba82630a9901de15882a104ba12a41c5808b00ee2df2016cbcd03ae2d945b8837d06f60e041cf8373005a075c5b28381073e0dcc1f98b7116da241443a860301962d8a1f9c39f03ae0df41bd8381072e0e741b9871f03ca2db45b288330c0618044828131115a2dc4435883716e22d8c43581e7032a06741f98b3504ee0ae415286f510e10fce5b68b17087a17545b886cb16e22cd413b82b9054a1bd41f946cb96de1b2c4368276906f154435e471f83ca2dca016c3af16da00b406580d116c6180c4198b730e3e06ec20c883690ef)))) (q (q (ReplayFast.packedGroup 6 0x178c20a40e981d2063214fcc310ea505ee0bd8bf3053d267e07b848c91273b74448478b9e1a15ea3b5c35f06770f041db422d85a208b214fc35f0675069e7c98fa71f7e12640d38251053e0a3a325c5350f15088e15082228b8f25dc49b88930aee1dac469436f96c616bc433864a853f0dbc14f83371f7112fe6ee8de5097e171a285cf1d1e6108165b2853f03ba142c10287ba92eb377413088d3124a1e62164c459089d07d60fa82c8869f09041a78974933b2d94276815f0f7524d629985c480a70084049805285932d9415e82c88e5702ac05287d289e718ac27945d186ca3eac19b8fbd0ba21caa499c5a30ebd24c615d83da8fc7079436546d581461e8436a45b38022003c3f142658b660992089c11304c916d62d985b4865f044c2da425f865e097a128c32f04a116f649885bc919724c4783489192623c12101c203126902de05b8934849738b4125487f9b8224ca165c3f505951ffe4658b708fcf1f9c5b442c38c7e21fa04cc09905850dfe156837e891f075c24746af8e261aba0d9c1530365071e0e38b628aeb22443ff449b8aea126a340cf1b0d01266e03f8212815f01fc05747c596ca180c3e249998a3a13da4c9cf311e1a3c6a211c083084514de4e285368f331e6424d449d893a3eca100c20104752626708857291232624448498f944628842e2497592ea102a363cf0d1e2d0d365b180a90d8d08961a6822489e30a140f2827a88732d8c21b84f1087126361e184be8aeb15c41da857486c7126414f8362893f283c24f498b8bfe0d1a49bcedb126d26264c48e10825f34d40978d329313137c6f949839306126a4c3c3651f55261676788fd1da1260e27485748b0b3b3c76888930b091ee649b88050f71171e3ff83b51c21041e2e3823f01ee342468f810700650a9e5b282a7044525fe715824a92fb264c34d497b83ca16724bccdbf126511862308457089d25de76c893692eb0d241204973891a0f0a11acbcb0469127624e8fb492cf0f0c6f349659446288420a496390be20ea274c3c309a90dbe274836e8af315dc45c857892c33ac4761491d923a08da491ced9126e3c02002c259000a1f723ffcde71be21ffc6fd892292bf3c5c40e495d9c4e08924adc3c31bce37ea4abcd0916c634743a885708e57126439546898a562df21abc3570935127e50883a2893b127424f81828baf216c37c40b191f21a2202ac0550162175a28cc29707b21462214c059085113be059828709dd0f361e6855c8f1714542b4415d8aee15e20abc15d02ae0e8a3c4c7890f1605fa4a9cb6907920c621f9cb7315d60fca4a7c3b103820f2a02fc27300be09d24a6cc170ebd252e049818292930abc06582728c433b3c3108ed0928f1664350856a8a8f1bc42a3479b86421a1a364cb6d13b61b2239cc6ef0ec51b663b486d90e711d4e5b6896f0ea513ce3cd84f2862f032c18b49458eda166439942ef85de2dba472cda311c9250e0f3879d04ea0a124a0c3dd077a0ec249fc2410f7524f61ea89bd075d19ce4de867289e7180427948e5894223922f4c2cd0bd2107249dc5ad01b924e6482868691ef0f544de83b086c7069c274836291cb13ac1e1470981521c222b7c5e30add20c638587d2828f051c41848e1911e0df212cce0704b23822363c437073a168c278cc0709e11936447878e81d303a4078875e82f72dcc1af864c82b7056c0bd40ad939e02b22efc88f0ff9161647c818c890b0f1c225c3dd077110be1528b7c87cf1fac3f4869111ee06321b1c32f06de1b1a14cc58506dd070e2998ae7089503361b180cd11c2177c14c8485038610bc1f38f3c8e93238406687488af30d8c2bc434d819a23841a645bd86c616f21bbc36306ed015e0668056852b0d8c06688e10bbe0a522b8c0cd11c215c2130c0cd11c20982250c0cd09410d5e06688e106ad1e6606688e10f3106be06688e1035d03de06680f6878723841e1425391c20334129458f91c2163a005c8e1001637646f7432f91ca0cba1b7c8e506dd24de1b18eee926b23846eb493391c23752498c3631de114365b9850d17a613da1dbc3af175a0eda497c3e101960eb233fc7e90cfd24ae27683ac84ab2da41e4861c843b23841b180cd043a15e447682548e5723942c3872a924b0ed46f849239c26377426a491f8b5e041430245738ae6089248ec1630eb524565b98ae907e50a8e5b4818305460b5c18f491382962282483cb6313ae1eba02ec05d030523ce2fe88d691df2dcc488804a91db201475d48e596de4014261900686c73b941b18ee516da2434773436396d60d8c77344cf9c02133a12cc25904ae060a471cb6b120a26f41fc48e19b96079c6e6477396ca37cc6ff877291bf03041e483ae86e32dcc1af8370889f114c5dc844e91bb102c27048db89da2d8a340cf310d0123663eb8faa91af231c464817e8fcf0f4c3f3460d85ce03d20c5c18b0c19234e2ba849a882f2da40c1803b082d2346173851b08a5233e17385408fc318c446487e09197101c3ba84a8849f381c1278e088e7b0544149873c918b0f8405a83b08e9f05fc3f7855e810303345b18d1d0ea2020211ec40b047908fe11f80cd99e633d43a780cd16c522466f38dfb1121230e2d48ec68d032104340478f8f1e1e440bf423f847e03dc3a88d1e9183101c29e46078326181a3e3c08d0112154a1edcb6b0b8a) (ReplayFast.packedGroup 6 0xa1c13c4a2f945e2da244dc4c9107508a6114840a87472dac48283a2911b273c45285168e9f226c446874e948b37fc70a4a4394d229b45bf4a41825e0012435c6eb10d523c66ee83b506ad1c2605280a70e1120464088b6481d703ac4784a3f96e213641c54a3d8c06274c17d422d845a2dca51dc65f0ecd024e049804c8e771b7c39d45738ae20ed42b946578cae2d8a138c0cf04e203442038b7090f3053c43c47c596ca1e743e2427184e2211c5b4456989862c5c2b4490d921224343fa4847908e2dc20a0c14b028103a644a80e88c7f2d8c42f863f079928e638c838a8a8f19ec2a34a3787f62dba2e3cec312ee171c76842fd89760bf251ac8c706110bbe1778b7094672d8c31f89d7020928c65b185af08b927ae4848b6c938f2dc425d89c693c31db42cf87608abb2d8c2d789db10ce180c11341bb8376143a146c28d0ab927760bf88a50e9d27665b6889f0aad0f8e1f18b6c93330fac00181ac92532db4166889f120a0d4a47cc8f916e5242e36a817e91f317545748508895f06245b784bd095d236e16880ac8b4316542d080dc919b16b446486310e2e165c06e4235846a08ca280c1e70a01171e4bb85c711f23b3a280c5010a051ade50689f7140a17d214fcb6d0bf625bc58b8909053e20ca2fac5f50e6100de008800f0b6216bc46d803688272dc4209838a88cb245c23244978a7e1ada17fc247092e0bfa454c8a917be27aa3fac99916e5158626b84828987130c5b74115824e04542b043cb87960ba418c434796c6189c4e983468a6f049408a85368cfb16c42d7867d0219080e1018db5016e07146c88bc71b6d1ade35b8b728f0303043c04205840a2dca3d4c1dd0f511ece20787f4844b1ecc5b441af835e0892440c9e116d50ece46688808553273c1d941eb83d60aa214bc625052d1cae4ec8b7282f705ec5b9464b8c962dca32dc0bb0e5514265b98509187e13e22b1c56316c90de61bc8b728a6f27745b141db909a14da057c1db015d13ce48584f2835b06b479141bf82c606fc3b044739252196a172c2e508e528be25d8028945b12ec29e41ab851206aa515c843140128a65b884bb0ffd283e5078b6a944f1a7c40747658eca0632510c1a307d5287e36d81c8943b1bbc0f446b78d6e0e7c622850294371dd41c548e9899223a2373cb6b05ce0fa2080cb630d3e040412646d1909e210c13c46118dce1b4430840f996c60cac2fc80f888ff2dbc23f8bbd08f50ece19089db08420eca3fac53f0fe906b679280390359286644f88e911f2150250bcb63086e06342fc824c8f672dac17087b300e20e3a50acb6b05ce117a07dc0fb01e5283e16d838885b30b641764781850e1e02153cb6503ba0a9a3aac75516e5281e42187150eb9280638a8746847b08f45b247558e3e31143aa49fd8baa2dca4d6cae713e121de43b8178919f2da425d88ce87873fc41e1497387ea12a240dc7190951045e6d18d9109d625ca088c11702222db404b8321162e246c28b450590961b6214ac2e5162e14120dcc9ad0372234a066c2950afe033426e8ef885af0b5c176435396da273c0984309939e0c221a7cf2f1035014653a872e805700ac028434b848609141a7834b06a6060a387cb6b12221c3a4fdcae90baa2b6202dc04700b527d64298861057527ce6f287731c02159a33bc5ed137a19da2bac2e70725094e20f815b8306102c0ad4225847e16246d589791bce094c2ba822493e32dcc59a891109f127be5b9851d07fa13da3cccdf30f3124965b883fb0c9112be5b883fb09b612ba154c00d0552020c2a646ad96da274c35648f596d20f043da474b91ea2dc22e8c90916d912fe14381d70e950f0e7cf85d116dd089611f85891b5625e424683c3097e37741308225124a15ca4f6c77509dd27ae0a78489089924ae4e58030852f217c311425f89720a5c12f425782960852108c14f04ae0842077c0ef05990b961728b6c8a5b0b4449541ab8a5a06aa4f4c85d0f3a1dc24f3c539047527961bb85be93c7273c46b89b48a6f29dc29b44f58bc6203a1a0c34108f10c3e27a830e8e6f20f436f873693c31b342f4872493bf28242e249c393860ce245bcf2d116e065a018c40b0062060a4eec24d181e089a3b8c8430ee11c7e5b9879d0e3d12ce46b856483a3064c259404b96e61e4c02540778c8a01da0cbcb6f1f3e0cdc0e8418f832e063a4ecc40f0c9527567e2849881e316642b580f10ecd1dee29d8535085500c604280308a332d9429f877a8983130428c49d1811e13ac4bc49c9816627224e6ca790a79272e12189ca92570f84495418f831e05e24e5c14f042927260c982b50be1271e201853c937f3844125446d8fd611b23c0c6bd0f0126ee5b98b3511dd13262648b70936f3b742de497591a6137c4ba49ad92ea15c426f88d291eb100c428470181661c021f3c8f507cd20061e483b687ef02941fb46ad8c06147a19dc2ab0675141e4e88b1d10d2141a1e6c6ad1001097e29583cc8457097c11540b1816206321f1c51f18620f8a3fac1dd0fe926a62d78104934b062c254434d814e0d321d4c63f07510a6e796829a837306e424a477783121dda45ec5d31d8d1a56797829a8c23184434a43ef906a34720c2cd3507de34ca0a3c185028d13c60c488bd175613c235cc5a712061ae2422c7870cfe1efa147c9cf10890946128828e8ea7)) (q (ReplayFast.packedGroup 6 0x2776067877493a314543e742ed82f20aac176494b96ca252c11e40e996c616bc0748612889311245b449ad936e23b42de43ff82f20ffc0a582ea934b13ac4cf84e892bb13ac274478191261e04476c8ed1d85245e5b4833d14dd1d4e5b589170ea524a60de885f04e521fe1fd84d914591f0627589668c1b054c36f851b0c1909163e0834b16d108a6122841f04511a26292868890c70fec227408f811e25e443f886309191fbe5b686030fdd24664c688bb0d4e232e1da84c4916b0f1422f417d838a18442c48d911a3a3424149817c913725e40e580f6904714bc411472988220bc4394489196de136423f477d96d62bec2a944918efa210c248488d8c361dca436c53f03ba24da3f7cb6d13b6155a33fc48d09d10f9e1f3867e862f0da43ba8316898b37c4274445196e213144d2444d88a22f7c22647a996ca37cc1da8dfb137d03de07b897910fe218c4cf47898c222942048c58f0121041e2f8861b0b221dcc083443f8c4e10fa02bc61100ad1e0676f88908e9f3b7c46545bd9dbe16f22e9cedd119516de2e985b68e93174c76445a98b5216da38dc5a91d91092e709824a8d4f384c4ae4203840637a230fc2031bd5002e101800a816f02dc6f4461b816e37aa2f8c0b7001508fe3a48de6811f08fc0474589847e162207bc0f7011d176e1fa84c90a7915ce3a7817e835f06bc2b94187830e2dc22ecc71b14b515be52c8b728a8f1e242a3456791ae27722a5cb3510d914b648c888c8a03136c44d44af935a2dca211ca3d16d905060ec814085ff149417f43fd817e24a21d7c3fd0f510316062842285df22d45b942b5922e15ba145c9f90a5909fe204850081d3041407441ed93a61fbc4da41918d4e20aa0c3c1930bb1045e753803281231644048411386ba1dd2084c28b14a5041e4bf8112812328840894033806602dc0e28d910a9500ce0058033012237742ed832f0b6a387c0838ddd0bb60cbc70f85b516e2123c08b41079be2159c0f68b70812329b42da8a7905de37aa019cde90b220cbc2da8e1f13e6024470f882714f212bc0198107038a364413f410794e22dc2019cb73056a03041e4819114a207142c48d9101ee041c0c380331a3e17c408442b581820f2459a83af16e2152c6c881c514a20ad43c080670c922dba257c66316d9024653c809116e61e7414b8d1f01ee16244e88a511b2212bc5b8409196e22db430d89c914a207140488d908c372d8c68e862501ee16244e88a511b22198c30d8b648a970e045b7410982122dcc59a83b0832300d40c8854a8c2303dc2c442338466130c36443ef96d60aac39f42ef96ca0fbc5b841ed85de29a40c98055056a29ac4e48b73056a01543c38b3503da03dc3088d1f0f022174000861f0cde2db2535c78111be019c4284a699a3a03dc0f642ef94a207146c8838116dd09fe1c08b6e83db27446c884ae822f09fc1f78deb099e379c17780c10e2a216c37c8287106a07b42778117033a03dc68f82c30b5e18944ba82b711be2db41908b6b0e1a2c5c52786a10d0d0bbe68e80f716de0e0408b427f83ae0a1c5b9827f1bd6133c6f38a6903da13bc0ce82d105dd29a668e80f716de0e0408b45db94d629a41f78b7084ff075c143848f0bb6294407b81c51a3a09fc6c845db8b12274452885db1b210fbe2478a5114e616246c883ef01ed29e65b28df3076a2912539c1c514a129c64e48a5094df0b8c23c4a6d9be62d9400583b50b2529ae0058deb0b21159e6f58dff0acd29a66f88b650016164c2c884df1bba37a22a1c90916d90986130854294cf3aec76187b886870d0c5b64785812e130c1f1442386c2108a3c1c7830f0a0aea0f5c01303d529960ee89ca94c7288c473497587920ec2345c0eb0d151e665b48b6b05ce0d7c02d454392ea1e62287c2dd05a907be29984030a1d031e0ee86c481232dc4201889c80fb01f4048836103de031a07fc54301fd02160108019050e102c04281d709c12986438846a800f21240034a5f85d2095252ecb7312122c5c1bc48e7808200fc39840eb81d6239a3dcc7b912ed228604488a094371c345b9400d8026003415581f28a8f05fc3698546942b286c5b849378a421f3e207850e8aef25dc49b88ed0aed1cfe5b583d3142918e65b589090e7d07365b288670de207322fecb630c7217f41e6456f8f4615ba2a6c0c50f9e15321f4cb6b01060fa24c5c98b16c5296e3d2885f0ee1296658b83270a051fc64418c1710511ad669a8d3302521ad445c42498fe209245b2404b96e624240254a5785c6060a13fcb7303ba0abc0c4827104fd1a762d7869c8303060425e83f0918b0ad43c0427d879223120bec17d04f921f608d887c94ab2da401f84c5079201b2529c18904ed29466d184eb125d28864f9897e823f059c08f86ee91e70fd421d4441888211144a948e589a2135c5be47af865a0a5a26ac8e509a913ee20484c309f60de20d6ca21035916e62cb87668b6f16dc2dc88ed1d8d184e3d78b62891b08fc246443f8b5e10fc4eb88f30b5e219c3098604949f180c34ec9db0d3923ce479869c925f36ac4bc44f5937a18b427a461181ee189c68f452d8136027c05187a50c210c7e49783690a5900ee01d831e923b14bc4e5461790b6185a40bc8171239293629f8b6e928706240658943106a2d92525c4c909b61c543af4a4985420ac45be4a4783ae) (q (ReplayFast.packedGroup 6 0xaac1dc83e507ba081c5b7408389262da45b583ff16e22db448d89cf0fc22d945b786d5162e15e40ce819b055612040cc808310c622940f1854c8af32da45b88b6f097614b2240c19d0eea1bd40008729103205fa103cb6b0a5e12ec3738483040e1202249cb6909260e045b7449389262dc2291c57916dd124e5b68fc507fe2da477c8d0912162dac1e08a2716c61d441b78df31e1a16246ee80b7093227cc70f897f1bca368c6c8848d09d6246445b8ebb0782289c68e8261145a3c041da821d0afa1d140488a6b06ee3ce45b787b3069d033675d857f019a3c8c792803911350d3e5b78f9f0b8615ec420829d069e0d944c38fb31f6a1b340d384930a450876753821c923f247c5b14a2783ae25240628113076d242e5b28a2716d22dac1e080cb076e2dbc006835d0eea242a513c36f16d9242e25d852c90c71f8448545799f3e069a080cb630b5e189c4eb810089530cdc5b741b1850a06c2080cb630202289a1ffc3ff16e111c640e834f007215e42bd43e996d60d841f443ff96d20ffc5b742eb852e2d8a0a5c4bb07f60bac0a582b7033a14b21ffcb6b078212ec17383fb10c60bac0a584a90a7a067422c82ab08e20fa41ff49278b82249a520cddd11a62904130492784b60a6c1ef44998b1229421b2c841053a0d944c384ab1f7a126412845478fc2151a2b6cb73124e15b243fcb73162e21fa53dcb73162e22aa3b9c61f0ee521fe48484fc87bf3e7c5b78f89066e21fa07fc3df01fd29ce1bb868094e322f41cc4a69853209424eec99f0972347a340cebb1e1a1a045b648198e82145a340ceaf116e3b0c2e18a69103e3c042e589770956260c4ee822b035a1a0228bcb6d162e145a374cf170a160a6c12d887e8d23130c37441a78b9e069a1a1c9d31031073e0e7818c86371a442b1406b96da25ac1a1405d96de058429f831b00d601724d6c8b70d191d263a48362901b20342e94399901a26b21cac39507322df2537cb73160e012a536c4bb0a79296e2e0850b04b6296a0e5c5c10a1627ba02bc0f70396015a2e6c5cf0b991a06340829894d73a9c2d446e5914a1b92534c5c31e2e207c2f88a5b8b96210425588d904563ef424c49ef903e210443fc5cb11b217362558fbd04a2126624c829884db3cb4136436586ca17323ebc3651f591e463eb85cc8e8b3c7479945c39e36170a2f8cf1b1e65164e2f885928b1f163c2c945918be21642005c00b0b2112ae7f884aa8b0f3fc42c342999fe20a62316cb3516e502663c88098892312445b144738c5a11ca394c35d0bcd08d611a8b648d671ca45b7452d8e8a2dc2200c87f16e10ff62968b6c828310040a0423f81520ff203ec08f047d011e5b5804700fa1aca03cc36100f107461fd84db03a1217642e86250b4925e60f289ee81bf1d0406f405780ae25e252cc3770b81125e48d8b35092d23b65b9879311f113965b189d309c907d65b2816103e9145e30085168b4b16943508a4e813318ac04c45659d76347c4768a3c8a532da417387e6897324442b243d7897214a41eb828c94a712ec5b4495392ee254c3dc41d1897607424aec95d11a523b60ae8249049e1d622e9c5d311da1d3a35dcd350d7634ca4a9cd1f14a5133601f84cd05ba254a529c6b506ad28b67588ec30f71092670482491c0d008e01180210891277605280a70b09266605d80bf0b09260e00c801b089122de7538780916b175452e489b930222e2445c44706311fbe16883ae8f8315dc78047b79b56226a1c2cdf3070a2d923ccc9670f51148e4cc857e88a73be444942c98a46114a030c47100c20b223c0ceaf0df91d2678b88b68e37100c5b484bb0f310e164b383848e0f259c4c644ad895a15da0a2c1450a9d1bf63a4878085f32dc420782f88c272dc420186fc80a72d9400c80528baf16b43db45759d4e13ac10e451b8a5e15d2248c85f0c25027620f88628137026c04e849089db368c3c484a10f8111862a18ad887232d946f983b513050e166fd831d876a22ea147c3fb16dd07be757871a80e301c45b441c3916a2daa0ddc7150bad05365b689db0dc901c65b7840f000212ec529807105d20b9c5b585430e0e0e5c5b688a5162e22c43f789c7108e206c5b184d709a21dd452c836b0fe202b4343854d127a175c3f98385037a070c0f78279128214d441c407196de05345b5851b06be0f041c880470976103c2a08a2f00e2107c0c1814f08a905365b7840f0976053428d835f0002211c4e389dd03e6231c0ce81bb08ae2db447088d08387027405080a31552159c5b6414d8a86294c25d8b6f081e0004423871914b605345b7840f108e00043ba8a5316de103c52d854309760004009836b0d8a130c5b688a5051e1fbc5b183b709da0eb4190854d011a070c44784610a79070e5168ae708c214f20a6c7070eea066c2c0836b072e24f43f881c306d6150c207814d063a24b409880ad16d90c7618e84c30d890c762a1888b029a1fc41b5893d16da02b41b787d30a9a1fcc0de82790a3a081c18e41c38d8a2db414f84c3114a02b41b7854d0cce02343f98415037a070c103827894b700044238a5983f21dd2529cb6f081e211c5b2853f081e031c000836b0ee90a3e46389bd0c660a3a51ec48d09d2234c75d815d0d6a0872383c1930e0d1e665b48b6b0a360f043cc4a2d87aa0f0420a4a219d6212b233ec0950cf9) (ReplayFast.packedGroup 6 0x3460ce80d106b10dfe0cd814086c73ce45b281d70196109c4a4819d16da137478685c10a163c5c7cf84dd0fde3f140d64145808e065c0228ef71d762d941da8e1f1bba342424c8de51be637ec45d8da31b2212342758391145a3c045b78589016e27cc4bf88b7012229ac1bb83630fc226f448881db16d22d940eb8ae701960abc213894904f21b4438c819d05020a243ae8b6d0e16196c3e986ef0db61d1c53a8393137a24445738a051426288c4c784ff09f21d4c4b48567061604cc0a281e886c72d8c68e875106fe15f43a28b6d09ba170414d829d1f8a2da41fd8847033a066c26e8ef70fde0d8c1e143938582103c16886f7139a1454268848511c90d8e3c5826c832f065c5b8415b829e12240ad419796de0fec37f8047072634242c48ddd016e126470f809113e625fc53580451dee0ddc75d8de51b463644275848d123222dc0cb839b137a189c2f982b510ce189c4888b6d047e05342d2818d114a0d8a1cdcb6507223ac476187b91e023f141fd8b6d1e1a13743468f1707520ebc443836b16d21dd4428419796d2011477b8da31a1236442468e1f09d637741cd83910932379448c8eb11d763b0c3dc8f0116ca0ed46f98fc51a3e162405b89f312fe22dc023809114d60ddc5b68f0d09ba1a3478b81971d4e12021d4cf89124d0d8e33d86f8832f0cdc7c48b6d1e1a13742e1857b0536096c13687911f221f5c3718363032d0e6e0238b6d09ba011477b8d090b12377405b849913e6387c4bf8de509d6368c6c8848d123222dc786868d1f12024453583770b86096c58b8393139e0a7c5b484bb1f8a347c5b183fb12223aec296881b0a7a0e5c0ce819b0fe2134426b866703461be40de839d04c228b47808f1705360f7c06583fb0a3a0794168839b04f214d414083c7089620e21cec4bb025204bc52b809c87270e4c5b784bd031214b21c9cb6f008a3bdc68485891bba02dc24c89f31c3e25fc6f28da31b2212342758919116e3f1479c809114d60ddc02383ff1b46011c0228ef71a1216246ee80b70932387c04889f312fe29ac1bb8fc51b2213ac6f2848d123222dc5b483fb09763aec7538eaf1d860ea440d839d1e72219c3f983931e0225dc14f858487ff15e4780839287533ce470f8ddd1a12347c1768f0107250e765b484bb072d0e4e5b684dd1e1a1a344208f890b86207c7c483370f223e7c46c8fbd1e1a1d22176cebb05d901160228b7086ff368c2ba42ed945a25dc35a826084c70a9413c41b99a1212346f88ddd09d22d9475d8a3d04921b0c2c2815d037202a4520404596de2db41c9836f16ca1ecc786804716da137475d8d090b12377405b849913e6387c4bf839306de2d941da8de51be637ec68e8da316c61d44250854d131222f44698eb11d861ee4406868d012229ac1cc85bf03ae276c2d78b69073a26f47e283811b2213ac080821d1e063c5c14d829d07be0f0429784bb07f60b9c3bf837f0a5a033c068819b04c60bb4022437f89760fec1738397105e286440d86ef06fe1b443b3439d96da3c341c98b631a3a0dbc5b28df3008e387c6848ddd1b461d44250854d076a234c26e8ebb0b1202dc24c89f312fe37946fd8989117a024453583990b7e3ac476187b9101a1a345b483811e7213ac6c8821d1e063c5c7cf8fc50359011643c804487272dbc5b480cb07262da45b68047005a0dc45b480cb03e600341ae877507390e4e5b280c503ae109c4a4819d0eea0aac37a85e716ca0b040eb83c1035612ec3bf853d086a11a423787ba86fb377424683911be62d9475d856502ba040c767834b057d0dc604586d5010f218c46b88e0805b0f0429784bb07f60b9c42387bd033a066c016808705560e4a023cb6b008e2dcc0f2817b16dd011e0238b70868b189442f8694808f2dbc5b4804706e218cc1ff83a916da1a7c1b8834516ca075c1ff88c9008e231c1968497102221d45b48b6b07820df21d4cb630c7e16bc42f890714662db42ff891b166a210c38a87e10bb217541c088d70ae60ea43778a3a8c1729d4500437d818a1b321a2cb6d0d3e2d940eb8b69008e0dc41ff8b6b0782031440c8b65166a18cc41a87e10e2a210c503891b139e26d44dc89c103ae1e9c19685d500022294305837d0eea0ba429683f51456063435884c3160e2c3c43a8339068a1ccc2cd87da9033125c40888750d9b0e740ce819b0eea0aac37a82d705b628bc0c1469f808e152c1b8c37116dd1a764a98f008d2b17e434f869c8af33aec6ee8a2d09d60e422a6c4eb09d1124e40e8987095217321b8c04716d609c45b481f306c20d743ba839c808f2dc40238b6b16e607941b844819b4613ac51e4047808e2da41c08b6e873b2dc41fd8850840f1be421b41ad903a0cdc1b2408389d636446d18d091d4e28f2023cef91d76377468484991bca387c6d18d91091a13ac48c8b6901062d8c3a88d1d04c228b478083ff09262dc45b583c10b1202dc4f9897f116e0244535837716da3c341b785c31e2e2d946f98745076a075c10e857b0d2a0a74103819d03360aac0d681bd16de14bc17384bb07f6011c1f4853d0ffe1ca4234840d05a906b65b88b6d06de2d945b189d70c4e16bc7e28105073a1c945b78f9f0f6617344c3826d09761dfc0d6420796e22dbc25d852c81072da45b58b7103560f04065808303ae0abc4a480c5084e09e40ce87750502))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c44e88c31026201c6c88a07112613ac0ed848d0d1a13a44c48eaf1d86254c7808f1705360a7407e88f102ba15ec1368987034e15fc79c89bd0e8620c4500828b14ea24c207ec4950c160612078c047019a2b9c0228b6d0a122052066c045019a2052068ca2d1e0103365b28b7116de0fec06683af110e0dac3ba885116d10336023804516de2db4786885f087a130c68f8d090b12377405b849913e616446f287a904ca29ac6f98dfb16ca0ed47e28b71008e3aec6d181d7106a21d46c884eb091a13a44c488bd073202b44068b69145a0e741ab40ad89ba2d941da8df31bba342434683a91e2e2da4753802d1d5e3bdc761869c81072d940eb822280bf12ec5b283fb04520afa022cb71008a2da41c08b6e808b020c022836f16d901160238d090b12377405b849913e6387c4bf8045012229ac77b83771bca368c6c8848d09d6246445b808316c62d943a88d1d1be60ed410e8ebb04c228b4780857d0e8a017c79c884116da13742e0881d053a3e7c4c38fc50a4615fc786857a80bf2d940eb808316c616bc023819716d2017c4d989a1015a000c35089470e12093442781bd012e09ec078819b075616045b782bf0cea0b5c20540ad808a011c0cb8ae7122226f402f89af1342055c04181010dde3bdc68485891bba02dc24c89f31c3e25fc6f28da31b2212342758919116e3aec5b48b630ea234741308a2d1e0237cc5b283b5043a15f43a2809114d60ddc0c6872516de3e7c5b684dd0b820a6c14e80ad0e3212ec29640ad935e238426e86db1f8a1f845978b2912222b9c77b81c914ea05144fc86af158602b2041c045008e065c0fe80830daa033443380d116da169423188a50299034643385af03fa032c5b68b1713b6066447b868702161bec38c8358819b011c0cb8b6902ca2dbc0658f39008a3bdc68485891bba02dc24c89f31c3e25fc6f28da31b2212342758919116e024453583771d76347c5b684dd0b8203342d386bb0eda09845168f010a163c3478b80d1037a0e6a068cf9f06b21c643ae86d103ca074a066cd090b12377405b84991c3e02444f9897f14d6011477b83771bca368c6c8848d09d6246445b804716da13742e0819715ce2da40fe870b0106347c0b28b6f1e72032c75d87dd1f3e066447b893d1d4e3c34757868d1d862104176829d1e023c5c40e898701a20abc07e8df1037234cc2bd8fc5019a148a068c0d106b2066c16881d39f8a06b20cccae716d207f43858b1716de196c41886ef03321c6425d852c83331b6c37586f9039221a442b8a7714ea0aec1f1849f0f86153a0b4c4bb0a590596023819701060dc45b640f184e61b4438c80f082af055c0b283308107011c0cb8b6903fa032c0228ef71a1216246ee80b7093227cc70f897f1bca368c6c8848d09d6246445b8ae7012229ac1bb8ebb16ca0e440eb82af084e252451680d104f21b4438c8f0105020a243ae8169032e032c02f8b6503ae0abc36889490e321d7402381fd15ce01144de8b29165e26cc4d787e1010617cc5b6870b11c220c4377874714ea05144fc8b6503ae2db44a4871903fa1abc0998aaf03d2216434782bb07c5020e7e28047137a065c0658b6503ae0abc36889490e321d7413c82890502011477b8ebb16d2377468484991bca368c6c8848d1c3e13ac48c8391145a3c040688427076a37cc0fe8589016e27cc4bf88b715ce024453583771a3e2db426e88811062170428580830e8e15f414d829d16de0e4c7cf80ac82d33ce44a08b6d1e1a13742e18f170d1a207414d829d16de0b040b481990afe15ec7cf81d303ae032c3a38fc507260d920e9c83111ee3a9c1be41999f261f5c7e28522828b26f41ed817f12da1c7427a40ad8b9a261c3c5826c80bf2dc40a28047032e2b9c5b6836f00be250c278887e80bf2db40a28047032e011457389090e161b5402f8d1f0b5e219c15a814d114a118c33d8207149d017e0228ef71a1216246ee80b7093227cc70f897f1bca13ac6d18d91091a246445b804716da13740cb814511622da41b88f0d0d1a024453583770b823ce4420829d15ce2424385829f0dde076c75d805f081227dc7e28f9f108e1c6405684eb1b2222c426e8ae71b46342438c819d03360b4443f849303ce0c9c78b85b91e021b4451681bd04c21be424a40ad815a24f40cc8ae712121c2c14f86ef0daa2c5c0f387a303a5066643f81e5033216b42dc88490da206f4165875f0c12072454882bb13bd06662ea81990a2e1d4c3ba874105d2154202fc045008e065c5738b6d12121c2c0a2836f11622da41b8829f0dde25040ed86d5162e2dbc2e48ad903ca103c3d1805f032e05140238ae716da24245b785c9081e2da41b588870eea211a02fc0ad127a0eb41f281d30e32206c02f842b0ef627420e9c1d3037a1f2436885570b720c920e9c6f903d220c43e585a70fe21d741f186091522212415d41b18336104a0a2cb71028a2dbc5b281d7008e065c5738045106a06240d881d316c6151433a81bd0b5e0ccc5b689090e1610e409d84bd103505165b880451dee3aec0238b65076a387c6ee8d09093237946f98dfb1176368c6c8848d09d60e445168f010b1202dc04889f312fe29ac1bb88b716de05141b18b630ea2347410e857d1e722db426e881d0e8a21047cf89870b820a74786857b0afe3f14291439b87f612ec1cb881b0ebd) (ReplayFast.packedGroup 6 0xdf65b98b350ad9093e12788ba86e32dcc57485d505e50a2e04789670516123219ecb73067a140a1b2c5bf0dd1049609286f10ec902b65b984f301590d8e5b98ae714b90afe2f08097058e0afa0fec28903f90d5e58b856f064e0cf662284fc84630d74381422f846208bc359432d8da611da194cd0906de02041c2432590961b7c16340ed8cea03b218fcb650bf61fac2b143178a2614d43e7430792a223a2176c4d3096a14f216bc6c70e890b2e78685c2856b09c430341cb83962db20cbc1970e0a0012145c6431b45098e41c826284f7213c421859c84e70c1c34883a6837306e45b48b6f03a22dc2136c0c30e0909861bd83fb16e1092e496855e84530aac1e083b884472db44ed89210dc9068e5b582e7034508761fd87aa840f130c11a41fd8482279c41c41d3880614320c2c3dd030907364bc8b728397246c58b86ac828b05145b2409d897602720a5cb7109c6064c1c6412f8556146a094c3fb097604a435d812f073a0274174814a83932da425d82e3067a15020dcc00516de09745b441a783ca05ea0d1c3c107d106662a58df2832f032c1f081c0830b0eec1dc416983ae03143ba894882cb0dac1b48a1482af0dac18b414d8336067418f414b96d6068c45482cd1269017e5b282af0976075c09d805f013a025416e8774828b1e840e6413b96ca0abc0eb801f004220445de894a821b17a40c6409386d60da43ba400596d200145b9851d03ca2dc420184f706d20dac3ba884680a721d404940478fe21a1a022cebb12fe230c45b8893117609243ac4005800a2da2013c9bf1196092a002c04500a6011c5b68909162e009c002871503762dc420184bb072e211c085c7f1033a066c46d868682031c2c0c640cd8fe20632013c85b0c4a217430189db0d2a06ec349400580a62db458b836f008e01144848ddd1a1212646f28589016e27cc2c88da3000a0e045b740059b2213ac0dd854b091a032c4c6800515ce281c14f8667031a1634385400583761c542758b17121213745b8885b1f8a3e2425d839716de1fc42968337059a09a40ce819b06763bdc786829f0cce0f8c1908097021a009c2d880050eb626fc3ea8f9f04ca29ac6f8837709d216fc4c480fc815b2b9c45a405396d202b4023804500a62dc42a18b6310be18942d784bb072e2db438a813b069a1b245588ab9052d02b65b48ebb1bba342424c8de50b1202dc4f987a916ca0ed46f98dfb00a62d8c3a88d1d09aa262445e859104ca29ac1cc804510be18942d780471b462db426e89090cae0d344ed86a30d4a0ca42ff8b6f015a2dbc1c040ad9b2213ac42187150c1223c4516880d015a2cd45988b2b0e3a0c2c56e83791f3e03342ea85b90ed21b22066cf391f8a2dc47c4802d066e160c0e540ad921213745b885d9015a033457381db061604041bc40cd9e722dc47e28f89005a0cdc77b8f0114b63e7a029cb6900a5024e408844880a72dc4022809316de2d940298071075e0cb4443836b032a28a2049cb691a1237740228b711be62d941da8053019a079c75d8da316de2db47538eaf1d8605146c884eb021625dc4a98ecf1da2008c4c1862510be1a54135840b0125042e022805316da011c61687a70f4a24240568b6516e22dbc0858ef7018a0f041db835d0eea05a2085cebb1bba342424c8de50b1202dc4f987a9008e01145b88df316ca0ed402980cd117a16441328a6b07322db426e880d0b8230b43d387a5121202b479c8fc51e02142c420829d02163c3478b414596e22d9441a410b89ba20741e140cd893237946fd8da31312250c6c884eb0cfd02b631989bd13c5014e5b48b71015a2d940298409108e2dbc1d7888706d61dd2056c05316e2011c02280cd015a2b9c5b689090203281c38a8843141628145068a2b0e620b342cd88f50b8902b65b48b6f066e2dc4023804516da13747c48ebb1bba342424c8de50b1202dc4f987a916ca0ed46f98dfb1b4603346c8848d09d613a44c488bd0b22099453583991f8a04045b88047008a2dbc5b68ebb1bba342424c8de50b1202dc4f987a916ca0ed46f98dfb1b4603346c8848d09d613a44c488bd0b22099453583991f8a217c786802d015a3bdc45b410181e2032c79c810081fb3ce419d89ef1dee26b2066cb6516e220d2029cb6916e2014c5b28403108e2dbc1d7888706d61dd2029cb6916da011c0668ae7121214445838f9f0a1201145b88053095e3ce45b28b6f01fa2dc45b2883481fb032c78680fd018a07cc1ae8775097614b207ecebb1bba342424c8de50b1202dc4f987a916ca0ed46f98dfb1b46364424684eb09d2262445e859104ca29ac1cc804709ba16fc022884316e22cac598890915ce3f1477b870b116e03f43468841053a124c78b8f01145a23c468f88270b5e1a54377839a819b2da4023805316de03346c88b6d09ba01140788f391d76377468484991bca162405b89f30f522d941da8df31bf6368c24684eb09d2262445e859104ca29ac1cc8b7101960cdc7c48fc502033e7c78685bf13de1a3445b8ef7029503c63198b350c4503365b28b711069014e0228815008e011406680f116da13747868d090b12377405b849913e616446f287a904ca29ac5b28b7103ba2dbc3d98ef706ee16fc29f8875037a014c2248ae70a861c2c207885f1a3e214c4308df31bf60ed47e28ebb1b4611845838f9f16d2)) (q (ReplayFast.packedGroup 6 0x23da040c78d0fd21b5a028c02d0196015c4258169005e2db45b78b6916d60f041738b7109760fec417852d072e206c0ce819b056e26544d789b30232014203ec9af0fc22384438406b8dbe212c57485ed058e07fc4848995135e26844d987e1010e2384407804d0246025c0358473031a04f442a40398fc200e202bcb6f07022da2016cd090b1234745b1875100ae186c2c88b6d02d23aec70f8b6f022601f40dc8ea7065e0e641cd8d911b4613b4040836f09d61dcc3d483a71be615c4535839d1d5e171c7538eaf02d23aec46185d316de2dc45b48fc5066e3e245b684dd1f3e00b477b8f011e1a0d9203ecb7104622dbc1bf83fb16da044c26e8e1f1a1234745b1875100ae16240e8888d12fe05a40838a6b076a37cc5b9802f0732364403e8dfb11760e740768da309d6126c7588ebb117a28b42e985c1000a3f1415f8ef71e02068c1d481668347142c7cf8b6f1e7206b47868f1681db08c45b78b7103ae064c26d80ed094d044e11881d716de2da45b5827f03722dc410e820f04120f040d1877902261b9a13fcb6b04622db40b4802f16de2dc413f800506fe0afe5b883fb16d212ec17386df10962d8c2d789db07020f043da8397108e206c4178a19004a11dc28282ab1166285a13fcb710462075c5b7819309b603b4253427b90960d6a118cb6d06de2d920e8c36f16d905a65b7840116d104ee5b585ed03aa251416740cf803204ea006c0cf0019021e36a808b010d00e65b98b170f1a19bc1b8402f83722db45b9802f1212387c7cf8b6f16d234242c485ed15d600e47c4833716e23f141c0840103a212ec1fd8d911b461264296881b0a7a13ac246861b033a259c2c884cf12fe09945358169032e2d941c2839d03523bdc7538231034a04e40d88797014613f2118cf390d0105a6684858916d22dbc5b681d10932186c1c084eb1b22368c2468967099e164470f897f04ca00e42008a6b16e212ec296819d03360fec40d8ebb1f8a0cdc7c4802f09ba3e7c5b18d1d06de0ca43a88b651be60e7445e849b1d62299c2e981691dee3c04786836482732d944258b7315d617b417b81390da60e7c22781ed83ae0b1c44241b181962dc45b484bb072e2bac48489bd034a1f8446b865b02fe01440008309074219f43ff41a9805a2da20cbcb7315d61e3443f41698b5e276c42583970bda2da41e082e70556286441783110a0a24f421b85450ad505761e58552816329ac53940a38f2e11cc4ac88e2807300bc5b68b731212137470f8f9f16de2da46848589037e2d9401c8f390146364404781d7111a041c4bf80b11d7629ac5b88fc503a2368c275848d1d4e0e141ce8eaf1d86057406582af084e0b044a4894104f2067415b8f0d1dee16fc3c0868d035a3c5c780897706aa014c5de81fc82bb028c5b48b6f16da00bc05881d11d4e2dcc48481bf1b2234246d1848d011e387c27583851d5e1624446897f020e29ac1ce8ebb11862dc47e281db007237cc5b284dd1f3e2d8c68e89570ea2276c2d7849b0b8e174c2e084bb07f60e5c40d86ed02d205747678ed11332261448080f9061621bc19e82ef0c420aec4ff87b1035105a679c8f030a1606b47868f1681632da42008b6e81472dbc1c08b6880732db45b9802f121206fc5b28b6f0fc202c45b98909066a12cc051803881632d8c157805b0143231c470405b96e6246c02d8ae910961b7c43888f903ae0afc239405b86ae2dca01ccb7310e20cd447c402f805e2da40dc803903da2dc2028c82f0a82141435c80b0805f2dcc017803916da2dbc5b281b90f1a2c5c5b48b6b05ce032c1e08b71075612ec1fd85310a5a066c0ce82ab00b500be5b8803901962dac5b483c116da2dbc5b98381075600bc5b48b7316da2dac01c80cb075606fc0f68b64805f065c3218005104213640288361036205a43ba817916ca28fc2a48195005e2c5c36a840904fe15bc2cd85c904f602841868a250acd07b615780cb16d60f040b481d706ba09e4105820d141d06fe5b98b170f1a0cf2028c2db046100e65b58b6f16d20eb468485891a3a2d8c3a880570c362dbc5b483811b2201f426785911c3e25fc132808116e23f147868b6d13b62dac1e08ef91f3e07446d1836f0b5e13ac1d38b651be616dc24d83771d621bf41dd8b7316c62db419a8b6f16d20e047868ef91d4e12b478080391e721f842ea87e116c6189c5b9891b0dbe2ba42d7836f10960cd45b889db0a12079c3ca88d703da0bbc43889b913822c3c5838001114a0ce430a81bf0cbe014438e41bf83620d1c483858112b206f442c892904e606841858a85037d00e678b82d705963f1477c8f9f16de06b41a78f231e4a00e4200898111720eba1ddcf89066e100417384bb07f60e5c5338a19105e206c780850506ca0fac21b88cf0eda240c0cf43ad87762da45b88b6d16c6276c5b78b73032619240c3867506b206f41568b650d5616ac1d583ac8777100400243ab8e1a0eaa1d7cebb02b907465b881d0875b2dcc111856e8757246c0f9405780ae1262064cb65019201cc4ce43a98e1e1f841d441678dbe1b3c4f5884b0b5e2bac2f689bd0c4e1c3c3f0867702ce223c21b813d0d32119433d88548753223c438426d84da00121d3c4eb07090d6e3b685990e7509b65b8819306b609b21cecebb14e10e6e5b884db03260fec253439987022da21c9ca530a79) (q (ReplayFast.packedGroup 6 0x12ec2968397021501f65b8814d074901ae5b88b6f16d200b4207837a80bb210c3ae8a011061015e3f9886b037a122c13c82090899012e0868b6a805f2dac57d890f0bbd00960dc8b65005a00945b78b7103e20abc29f80cb02ae09e410687ce804b2db40168b6f16ca14fc5b58b69004a07d40b082bd03ba08e415382350a32025c1238b71081e136c3e882f9056601743a0818f0a7a019425b82c108560f1c1ee812d076e25c41914025805a2d940ee8b7116d2012c5b7802d081e2dac002883f16ca14fc15982c5011e2dbc0168b71081e2d9429f804b16d6001416282b300ae1c542f6883f140e1b7c385802516d60acc38586df140e1c542f6883f137a1f843fe88e30cb604ec017888f0dde29d453b85db0f1e27d43df813d0ec500960128b6516d60acc3858a070bda20fc3c9806b138a08143c98b6b05661c540b1815f045a06543c7888f0efa25bc16686ef03aa01f40f44025858e1efc3dd816302be02641ea89c5076e0da416880c911ee0c8404a871516d60fd44b98a750bb600940ae812713ea1ce204ac73703aa0c3437782cd0ca21fe408780950a3e21840b9862281331c545b585ed107e0fe409d811f14ea29dc4fa81e8811f211c4e3808f16de00b45b2853f0f260c12047c08f07aa26f41db836b06d21dd2047cb6909762dbc016840f16d617b45b2853f0e22113c22d87bb058e054c28e80f480fb29d44fa406b96d617b420a809b0c99015e5b7802d16e2103c5b4889c80972da412e8b6e805f2dac2f282b3106100b60168b6916de00bc5b7825d16d100be1308004805b2da45b8806b1e723f14017802d16da3e7c5b78b731a12162413883811b22023c30d85910096209440a807d16d63bdc26e85ed15d63a9c02b8da309d612344b384cf0b6a0cdc12e83fb09763aec423839711063c3404c8f8901622ab405187990b52230c1bb85bf13de1a34449898300bd02c604c8f8916e22da40358b6f07f6211c0178f0d005a09bc12e8ebb066e0e0403e8b6b1d4e34242c48d91011e186c2c880571b4612342758967099e16d45b98aeb16da242426e8ef71e723f143c98f9f06f229ec26187990b52230c1bb85bf13de1a3402988928147242414f81bb059a199c190894e813300b4025882516d22dc45b7838100ae205425d839711060fec423826904de2dcc03e8b6b15d617b45b6890916622cac017883f0f261b7c38581ff058e211402680a3012e22ac04c86b70b2e1752051cb6b1212130c583823b02c607a404acb6b1386047a02bcb7300fa2dac5758b6d12122da45b7802d04e21e4c0c38a7b00ad01f60168b6916e201ac5b7827103e600341ae8775097614b2025cd090b122da45b8806b16de0e046c8808f0c36164479c8fc5005e2dcc0168b6d1f3e012c312862b0c5e347c47683fb1f12192419b825d108e368c0cd819d09d6123419d896716d63bdc2678909032e2d946f987a91d4e099403e404b9a1216245b48b7100d62dbc1c08d91011e186c2c8802d16da3ce47e2802f16e61e4c7cf804b16d22dc40358b6f005a09c40f9800d06ba0fec3ba884680972dac77b8909032e0fcc5b28df3111a3a9c0c385b51b461c543d684eb091a347c4b387a9012a2dcc5b6802d00962c3c0cb8b6514de2bac2f6883f0f262dbc36f81db03ae0b1c0268097013223e42dc89c3013502567c4833704ba01f60588129035d01ae5b8802f005a20fc5b9879316da2dbc5b4891b166a28dc44e807d16e600b45b68b7116d228dc48d802f16de152c03584bb034a211c1e0802900bd01f65b5870f0a961c542f68aeb009627c44de82e902aa01ac051809b027605fc1fa8139072501ae3198b730f262cd430c81bd0a962d941be87e100b500be017802d16c618945b9879316da2dbc5b4806b16d6242442f8b7109760fec296837b0a7a183c4ed85af072e09bc13482970a0218240e380e916562cc40b182bb113e09ca035c06b005e2d940168b6f16d209c45b884bb06fe0adc0ce852c80d72dcc01682c316c5015e5b281d716e219240b082ad0c0e13ec100402f86de2db2016cb6f02d200b40178b71000a064c26d84a7082209b2028c67b065900e6184817e805f34242c480571b22023c30d8591005a05a45b9802f1c3e2db47cf8b6f16d20cdc275805109ba2dc47e2839b09760a2c1fd8da30a5a133c40d853d091a066c0ce897f04ca29ac01c8b65070a0e740768ef7116e170407e81691d76015c6c88d0916d22dbc5b9802f0736368c24684eb011e387c01c838516da01445b884bb07f6206c016852d033606745b280ed1d4e3abc76184dd0b12186c14584cf12fe16441328a6b073a3bdc45b85c1055e14f426884d71f8a032c4258f9f0eba075c13c806b00fa3ce44a08f0d0d1a06b478b8f0112ee3b3c0118983019e08240fe802b04a501ae2f68b651096075c36f8b7116d212ec1fd853d09ae14b40ce881b15d6032c03582c705020824144820d12820134241809508aa0b7451440fd9f1203f408987970f2a06c2089cb6515d617b4484884b16d226544d981a5027619cc227872d08ae07b207ecf0d01f903b6065884b16d206a415b875d03ae01f4035403996d22dc45b984bb16de0fec40d83970736014457585ed16da242401680cb162e1fc40768b7116de2da425d852d033a066c028802d01962db40d48039056d03b604082cf0f36) (ReplayFast.packedGroup 6 0x6740cd82ab16e62d940f98a3705862d8c03c8775000201845b98b3500b62d92030c4bb00c214f203ac2ed16e101160228b7300ea1f8a049c15716e101d65b28b71008a2dcc0ce819b05a21474049404596ca0304022828704ed01165b7804504ba2da2022cb710182066c0ce871900ea3ce45b48ea711be25d416982b716da3c343868e1f16ca2dc406081091b2207140b38da309d624bc083877312fe29ac77b8b6b09ba27940b480450d1a210414e8ebb1f3e06e409c81a1103a1b7478b89231da2266425d839701f22d94060832102ce16bc25f80c681f312fc5b140c796ca03e40de8a4680eb2da403a825d16dd01d65b48b65097e2d945b88b6f07f6211c0ce819b00ea0b4429f80c680eb2db45b88b6f07f612ec0b3881b072e07ac03a8b630b5e275c1e4891115d628d40f481c9035a26bc4c882f7026a0fb44148769059e0b342f583a30dde0ba450c41ad96ca2dc406081eb16c6059c2d784bb072e01d45b783fb1036275c57581f1035a06f452341f196c612e40f541ed87f6206a0f4c16716ca03045b189d7119218f448f81bd148d071e5b185af13ae1a6c457407596e22d945b7807506be21b2050cb71096e134429e407596e20f245b78b65018201d45b68b6516de07ac0508b29135e2dc406081090dbe059c5b185af13ae0f241fd84bb03d21ed44678397103611ac02086ed1006074439188fd06160dc203ac3d707f612ec1738529119e211c29e819b045201d40e682a1148d02865b68b631222071c05087e1039107ae5b48b7116de12ec296819d03360fba0f4c0c116e212ec296819d033608a41908b6d07f6206c1cb83c50f2a1e5c46b81e916c601e43ff80010e52175c43841e98f2a1e5c46b85af146a21c439087b5008224ea0edc83d0dbe245450288e6839f1aa40e741d5897e37c20e9cb17139e246c44f81590a2e235a0e8ca750ede1cd20e6c561059223920acc89f02b1037e06f8614837306e45b741c994c205fa0e3c9f905ed06fe3018b170d2501465b5891115d61c3c42587e1137a17b4045808102aa0b3c028817e83733e7c07641b59b2226920d8c9cf127106be3b68932835b247c30289a712f900e60ce8333007106865b58afb02ce36440e28a5116ca13ac6d183851176267c7038e09049234743fd80b3055e17b4385884b064a06340d0875c82d337cc5b2816902d500e60ca85b30b620c4c3788038823f267c08f41a9907a1e4c48d8b170c2e19144fd40ed9f120cdc076418f831e2dc20d1cb6313ae26a20cbc76d13c2167c4a6418f89b20e2a035c86700d5061e43386f882f712fc5b141738dd61da437c83ed037a1c045b1416b8f12368c6c884eb133e256a0b4c4bf1a3903b640f80ec82773c5c2f8813a82cf24945b7416585fa2dc20b0cb73123606fa02dc7e100b504ee14d813a82bf16a4275879882af100c423414d850a06242ce413d8eea09da09dc25b01db23643c880ec81473aec45e80a2823304644ae40f5966a1eba076c0ed01ea29a2098c9870b9e03ac098822a808b25fc022402d9dee034478b874510820dd40168139930e173c075825102630a64096c0ed095100b677b80d11e2e00b2094c841024f23640764045916e093c022400b8406002a091c0fd0c3d047e383831d098a1a9a08cc02313060962016cef7005903a65b189db01d1028e75d80a31d4e1b7204dcebb12c2026a089c3831df1043e51087c0805b043c055802c81a33aec068410f9dee2dac40e83f7005b3aec238400596e200b40028b6f081e2da45b28847033606743f7409b9d4e026a002c00506de2db2086c6ef143e0632085c707004d03fe27382b101fd03f63c486110f6d03d67de858681db3ef44ea40eb9f8a12aa064c9b70b85030e1bb85c2816326dc2df40a38b7a16fa04dc5770e9d02660988272812b072420b409383a62dca03ec4d916dd01ae1a18b6280af13345b4402584ca29aa003c97f012229aa002c00516ca00b40128b710f662dba002cb6f16d20974012802d16de2da45b8840f000a0d9c4438775108d0016012802d16d22dbc5b8840f000a12ec46882e7000e07e40fb874b138e067422c8876800f00145b78025005a2da45b8840f097623442ee8457138d0016016802516d22dc43b5806b000a2db433789cf00ae2c5c48d87e10a961834425878d16de103c57486d5010e27ec2ea886308da159c46b8b29165e15cc00088a505d21bbc19881e5070201f41a9836702d61dd425384c901d61a2c1f3886b0f7e290c5088857000e1964397407d96e20c5c000876b081e148449b83fd0a76025c03e84a70b3a13441058839079e0e2203ec19b0eea030c0f5406b805a2dc45b782f9032500e646b803880af00940168b6f03ca05ea017c6310fbd009604a8b71005a07940358b6f081e00945b58b690196015c5b88b6900d6025401684f116de103c0128b6b16da01f45b6809516e200b4278806b004a2dac5b78b69137a24140438099000a212c57d802f0ffa19bc2a3867b140604ea03ec07d000a212c57d80930a860a7c040870b031a1d7425d881a81272dc45b7840f108e024c0e640578372147425d839710362db402b890d0ad2023a04ccb7103ca1cac065840f09b210ec0b284b7036a208429d83bd04c60f1a04ac06b16de00b45b8840f004a2dac5b481e50a3a1c540dd8b6d121a15a4047cb6d16e2)))) (q (q (ReplayFast.packedGroup 6 0x6f442f82f481db19a4335876680a3014400240cb837a205417a40af8e321c543f1405182ae00e40f280cb00a202145b28b711392100c3fa867901da02bc5b484bb1036050a057c6f903761c643f14051815e2d945b889c900a21f8c38c80cb0cf21be40ab81e508061fd40768b6902872db439f84bb10020e5c3f881b080a302bc5b2815703ca2dc420187f501da032c4e486790f3a2da439f84bb0e2a01441cb829f02860332057cb7116d20f2401c851d14ca055c05784ef13da067420c84bb0a1d055e1b4836b02ae1dd45b840278e0e009a07cc85b0df203e4343404790b61be4023415d89920e2a0abc09316d104960738988800f27cc003400f83362da4009800f16de1bd4423412196e61e7408b8911166a0cf208fc6f5031d045e58b8b6c821703dc6d184eb023d04265b582df038503ce09083d101e5041e0f08912804f377427580268203377430880b70f1227cc6d18d9109d6267c08540f9962e2db2078c5930b22137c6ee80b681df02d443e40ed962e2db2055c1bd10b609e2025c0ab0176012a073cda30369031e45f861281332dc45b4845100c61872047c7151b22368c4cf8d1f112a281c1a28100810316bc457407796c616bc5b689db0c0a17e422e83e280b72da4263834080a308fc06083c911be0ec41b68321112d011648d805a80830c844e78974807300e45b7825d16d100e601c8b6f16e2062425e852c8073014401c8b690182011201ccb6916da01040b3808110b601445b88b6f081e00e40208167010206ec38a8b6f00a201dc04c8b7116da0104040885b0f0e014459a86190c8e06a438d407780a2069c5b7403996d601dc01c884716da24140dd871516e2103c0cd826f05a20a54047408196e201440408b6911be0dac1b487750fc502065b480ed010201445b780c70e321f8a063c0510fc62dc4028840f01420f2402080c102ce06740cd82d10772031c1f283dd081e079417a864b098210ba063cb7116d608fc5b68905139e103c5b1866310ce180c0c389971362031c172808e818f031c0e3818d0dde03bc2ed80e70d0503be5b185af115e1bbc0c685db01ce1cd2076c08100a2069c5b740c796c616bc0d189970d35020602887e301022dac028871916de2da40b380410182026437c81bd05e902665b68543162e023a040c051018220dc0b3804100a21c6406080810df206f417a408196de2da4028816700822db448d8b17011e059c5b8804100a22db45b7840f0e361b540e98081031a1fc42ed827a81032db458b878d0f660c7a028c05116de2da45b884bb0a590146040804100a22dcc5b68b1701322dc40cd819d010203043cf409996d62bac52e890908122da4020816703761c545b880c112ea0c8434387f109760dca040c04100a2216c5b9878d01e1017e70f88bb03aa05aa028cb7116de0fec0288719108e2da2028cb6900a2017c5b5816700822dcc5b6829f12122dc4060897509760c841cb88970fe202040c6407996da2d8c2ae88670b5e180c4ed81870c120f8c34982fb12d225b43b680e70fe22a440e7869702de1cca028cb6d00be2dac0208b730f1a014453d406196da2d8c331806104461c4c390405f96e22dbc1fd805f108e2da202fcb6f00be2da45b880c1033a066c155816700822dcc38c879f00c206141eb83fb09760b9c29e81cd05060a9413c81fb043901865b6891b162e2d8c2ae86630446219c0e5818708460494390405f96e22dbc1fd805f108e2da202fcb6916e601e45b88b6d078a06740cd82ab05522ba40208b170f1a03040b388df0976017c1cb89f713fe12fc435806080f32dc40cd819d00821b545b680c116c6198c1118721056e2da2030cb6d16e61e3458b831f0daa05840e98b29165e26bc0c685a70fe223ac33d88fb11fe180418d405f96e61444179805b8e1a1a12020cb6f16d22dc45b28041012606740cd87ee808b2dc4049819d03360b4a020c04116de09745b4404196da3c345b7805b16e601145b88b6907920e0438a883d00c22d8c68f804116d22dc4022805b16d62dbc1c0883d0e2a2dcc4848aeb09760e5c02f8a010db2288c334866d0829017e36f883d02ce1c545b58b7312122bac02f881511060b342f6809880bf1b7c41e8b6b16e6242457581db07e617b40ae8a0501dd010625d805f0db2010403c831880bf2dc45b48b6f07f6211c7538ebb02ce368c1c08d91038a13ac4978773133e1e64461805b1dee2dac26e811702be27947cf805f008a2dc45b484bb072e016c5b58b7312122bac3c989cf137606942f689bd08f2238c16789551111017e79c80ed10821a34449898300bd02662a98a6302b901e6336863880c3059c0228b6f16d21c545b883c900b62dac5b9890916ca030442f85af05860ec403082af02060fec25d8847072e09bc1898883112a058c119406196e62dbc5b4838102ce01141618f3910be368c6c881c509d624bc3b98715022e2dc47538f0d1f3e016c5b584dd12123bdc75d8d1d133e057c3cc89e5118601e44ed81670b5e011442f8b6f107a1c545b8805b16d62dcc4848aeb0f261b7c03083fb0976211c1cb826f04d20c4c441889502c60634166889f013101e607683fb0976210442383970d1a09bc1348883112a224c364875909861032030c6f30dc21efa02dcb6d16e22dbc02d8b69097614b202dcb6f16d203040228b7104d2) (ReplayFast.packedGroup 6 0xbc0b686530caa1d9a017c0670e32211a016c9e511a6026a001cb7106d2045c1ae8b6b16da018c0dd81b50e2e01942d6800301c22da412a818f0082225c3778767109e00bc3aa802c805f225c3778b6d02e200bc5b6885702ee305c3b08a8511aa1afa017c3b30df618243af818d152223540cf806b0aa900b6065827880072da41e485ad00c60d745b5871716e20da408b8b6d037606d412a80030eaa216c0d886fb0d0e1684404887a8007069c6ee8da30406018c5b882551b22071452889f31d4e00cc2d6806506ba2dac0df871716da13741b48ef71e1a06ec0da8e1f097e0a1c06b897f1be209e43c085b7014a29643468f9f031e00b45b88b6d000609f2016cebb0dba00bc79c8841005a0dd409c8153124604642c2899f030e347a032cb69037a0d745b5836910e6045c5b68067002a06ec0da83c900ca039407080e300f62324032407b92ea0c840c788970766026437d8a1d0c121bbc343875f0ece067c54888d50aae15543e5896912da1a5c27e4065837a2dc41ae8b6b06d206fc08b806500ce06ec0da82a505721c5c03d85ad001206f437d80dd0b2a028a03dc94104fa25d4190818f112e16b450e860502c613240d6847508f601ec21541bf86de2db20ddcb6d1161042e6c8810a834b069412841b586da286a0d8c32113420ec20d6c4c90a7906a63ba86ca807300e400241a7807200120d2c29900a105260a48b7281b303645b940d581aa2dca046c08d16e503e607c8b72822f045c5b94045808a2dca0d1c1bf16e503d607a8b72810f021c5b941a184462dca0a2c14516e506662a58b72832f17645b941918f8a2dca0c7c29f16e504460888b72830b17445b9417b93d22dca0bac6d516e505be4198b7282db119c5b9416b864e2dca0b4cb0716e5059e3d38b7282c324445b9415f96562dca0aecb3116e501064ed842100810566491815382a62db20abc2e90f8d05565b283dd127d054e78684dd12bd05465b18b650d822db20a5c24109c105266c880f71bba368c4cf87071312066407341418dde292a09ec71512c504ae5b185af10ce17f418986f111ad028e0d88b6c80ef09e43f2819b0835018600f801b05ba0272004c633096200240f3855b00ee2d940288b73022e1b2c38c828704f206f40ce80a30df2066c155806102862da2051c07716ca01445b98009135626c44d98997134618c419380a316ca2dac5b68117154e229409540a38b9205543278414813722dc04d40778c4e01da04dc0d1027501de5b18633097d0026004807716ca045c5b9805081270a1c09e408183b2095a03bc6330c4e05ea004c00916d226ac4d9803900a2140c2048847033a01f2004cb69135626cc04980510a0601dc4d9805111de2dcc4d584fd15c62b74281814901262da43198ddd081212ec4d889b31346206c29e84c916de09747cf8009023e36440e28a511b46187c4f98e1f12fe050412e8ebb117a12ec40d853d09921fc45b989b11366277419b8847033a02442db8f8909d626ac4d184b1097e37c45b68f0d02b21a1c27484dd0a0e1f7437c80a311a606f442b809b12c21294310813b05ba248c2278ef708b21ca2004cb630b5e002443380810c1228c437986a90bee1b842ac407796ca18cc20484bb135626c425884bf0a7a206c52384c9037a2dbc12e8076829326ac4d9833d00a1024e5b489ab1366064c04984bb07e2140a0a0c1410c66387a0a0cd910216189c68f413b96da3c3426e813a8257092c2aa411f96de062425e852c821b00e4220892a820f0544411403190ca0a5200cc019003e008401840db850e111422382dd0d7a266c0bc40d992122db206bc10b0606347a06acb6b15ce1c2a065c1e5014b2dcc0f381d7014a0cf2053cb69079205e401a806c814b045c5b2407d850e2dac03e83ee811b2424364408b92362dca03ec089020d01ae0a482ba80971c6438a827480072dac4de89050006012c00280c70022000400a808b16d626f44828003000a031c0088001002a106401c807d16d626f4482804b0caa210c3358665083a023438c867b115a01ac5b1408d92d604344e681de80fb01f438c87150fc501f603e808d01da19a43b4883103ca02940a9830d11e62dba052c53304260a1a045cb7315ce1c2c377808b014a1c6403e86f516dd02960088015023e2dba045c0ed0bc619ea03ec04b16d610744b5810d139a01f2035c9d31315000e5b589bd000a241406380a5015216640458b7300d600140458b73018e07742cc8003015202940538b6b137a24140008a070dde12fc1438b630c4e274c2d18437069a09344c5817710b2032c33d80db01ae035406c80ed0ece1074426897105761fdc0e8812b054501ae5b28141140e1bbc143806b016625ec065871901da1d9c20e884d109219942d3875f033e05d40b682ba80d72d8c313806a8283004400a84190c8104ae121821a8117001459a8b6b0002052c202808b050e12fc0eb8b630c4e0d340de827901b603643f6408b96ca1b54045817f0cf6065c5b484c914d9031e20286fe815f0a1c15a889880e30a1c0c8405196e2014400280c102be02bc0b0836b06d21dd45b187e30c4a0c545b6815708060dbc2d789db09222d941958a4d0cc217fc182807116de05043f7819502ba05fc41d8973018e04aa0b0c051080607943628b6d06de2d9429f8b6e82bf100c1bd8b6882af)) (q (ReplayFast.packedGroup 6 0x7c00d80b300a20a1c5b28f89013a018424e852f0976100417480db0d7a02ac03588d301ce347c4de8415072e197421f406b880222dc061809a80cb2dbc5b883fb10a10166000852f16d500065b78b7107f600045b2801716da2da404388a8809f2dc426c804f082214f2000cb6b16e20194000885116d100060028b71002e0a1c01c808900b208440358b650272045c0f3856303c61dd40008b6d0c0223340bf406b802e053c5b8806516e21eac5b4406587f62dba00bc01716e1000e0028b650006237a02ac99f027e347a00bcb6900aa005a02ec00507b202fa00bc00516d20f2402e801700c612ec0598b65022e0e5c03281e30d7a101c16e800310360b542a8814302361d043758769030e1be43b081bd0b620442032c00501660a1c5b281170156012c44187f30145018e02a84bb00c607b45b74063800a12ec1e480b3050e2d941db8003072e012435e80ab0fe501560028b6500aa190c001801911bd005e5b783fb16d206744284013800a004c00b81e1035101760028b6b01122dc4059828716d20f4c02e81c100c6001403540638b6600d407d4055800a0154462405d800a2da45b583d30112018c0028b7100322da45b581ab07a602cc170842500ba06740cd82ab04520e3c11283e516de0e5425182d9054a129202ec00516d60b845b881ab07a6022405982870d9601741ac81e1054a0e541c783870556149c01a80f316f9018e08e8065006a01aa02ec00501660ae41ac405180a203645b54051800a04bc393808b16d9012600284bb02aa02d408b8975072e056404c80cc8043001400880170f3d00764f6800480332dc408f801902ce2d9200ccb6900322db45b88b6f09760fec200853d099216bc51a87e101e900665b680050072008427583b51a3e01445b88b6f00ba2da400e8ea700323bdc024812300c602bc0eb805f08023aec36e8923130622e4495809d12de23742998156815f001402484dd16d23a9c01980210072347c08085a900323bdc27583b500a21e04061805d1f120b5c12d80af05363c3478b4063800a0a1a00cc00501da018c5b183c5007214bc044801916d103b65b7805d16e200745b4406381e2018c024812302c212ca031c71501e2049c031885f0ee1018e0028b7116de2d8c16083c504be14bc04481d7048a018a06ac00513961c544c187590816210c3b482150366222a065c53905fd01760028b6f009204845b28039024603c45b8805d011214bc14380cb06fe084c2218b690a521dfc017806f12550176002804902321c540918b6d01aa26f450387d300ba1da4076896482df001405fc52b051902566c881c51b4613ac49780bb0a7a132404740498092059c5b2404980922d8c5b8800516d6031405f89ec809300145b580f1078a01245b582e716d101263ab845f0092079c14b4049800a2dc41438039078a14bc044891300b201241558195033a0e3404a84c916da16bc51a80f480432da45b884bb051e17ba00ec021003a0b8c04e4019800a0a1c13881d7003210a20a4c00501e212fa028c0510291036602880d881ab014406a412180a20482042c0510109026e028809a8277014409d411780a2045a0b6c05103710116028804481530144054413180a204c207ac05101e9021e028808682d7014419e416980a206820a2c0510289059e028819882c301440cb415f80a215ba0aec05103210566028818e82230144088415580a206120a6c0510e3d04fe028817a827301440ba412f80a2286a096c05102d1022e028808a82530144180412780a2059a092c0511059048e028816082330144439411380a2140a084c05102bd03e6028815c81e3014431640eb80a213f2072c1e703ae132a071c5a903de016a070cb6b1dee1e0405840c981922daa05dcddd16ca37cc1da80ba80cf364407b8ddd16ca37cc1da80670ce20492052c9870b9e04b405240dd94a21e240e28d1d029a3642058c0b116d9036e0898ef68063180c4ed889713b206d401840d783ae1d345b840b189ba264a02dcb6d1e1a02c2014c917005211e402d892b067e1a22061c0c3114e2962064cef702b102c605880c909ba114a063c4bb0a7902be7c48b6f1f3e0cdc05740bb8ce202ea05fc35d021102ee4c484eb09d102b640f80ac815f172c05740ad8b9602b2057c127014902b609480a4815320b44ed81a2814b069402880ea813302ec05480bf0642199a046c3e502a902160468b6c80fb00e406d407b818e2dc2035c03900f9019e0eb80ae806300c408b4065850e20aa031c039042d017e01c8084805f0f24044812e805b00e46ee80b7040605f46d140279bba009a001c00300ce0dec5b4400380ce2dc4001881b09762da2001c35d06d200bc0018005037e2db40da8063005a01045b4402d96d6063c26487f110162dc42758da3000a3e245b684dd022e3bdc78688970cce03e43ee8173030e387c25f8d911a3e00e46f881c5024604044cf805f1f3e37740788a4509d20094016406396e2019c29e84bb16d100be5b7840116d1000e002835d16d60da443981bf16da019c00081b500062dc42f7864307ea063c3aa83631146057c5b7818116d2136c0208a39112e13cc0568597108616e42fa813f141206343c185c480072da4033889d16da0d745b5800306d2045c43981b5000205ac28889fd0c0213f40dd83c9036205bc4b782fb0dde) (q (ReplayFast.packedGroup 6 0x2dbc060812516e20fec25d8041108e0e5c4ba8269005a045c023400f800e01640d3805100421c546c881c5016e29444f98da316de0cdc2c88f9f09d63e245b883fb0026006c77b8027001d00b6003800d0e2a00b468f8d1d10be22544b181af010a040c0b182068053001c02c81a700a21c54014400f801e0032014cd91038a02dc52889f31b46009e4df80270ce200c46f94021800200142478b708037001400180c1004200a4423400f804a006a006cb69001e2d8c5b88b6b0019003e0018001000a003c5b88b6b004203144f64031800e364402a400f800a0302006c00f001900b602c8051000200146f98d9101ee19c44c4848f01cd00360038b6d13b61894006401d834e00140008007007e0a4c1e4873d01de079c1754017800a000401f8293079206dc01e810c80272db45b48007000a00b44ed80170b5e217c0188609003a004c5b580f90212012c082804901a604b4022803a8097001401c8007005a276c5b7885f0b5e004c5b583c507f612ec17380c7072e28640a0404993b617e435482268077001c4ed85f90a6e147a018c0050002123a00ec001000600140098b6b016a0314010801c805b000c002800100262dac5b180b5018a008400e40178e2a001a009cb690006014402c80050012069c003804f0002004c6f9858f079213ac0eb80c1104e123c01d88df001e06c46d18d9116da3c340978203038a137453c8b6f1f3e24bc33889bf004a003477b89e5002e2d8c68f80cf00ce22dc0588841053a02940a98ea70dba248c01189831172014c205896f0f0a013200bc0010006001401c80070b5e005c5b78b6d079203040d889750026003c2478815104e20940eb825f09760fec2968397014204f40ce8895035e058c03e80851432130c04680e8801b000c0008007000a237c06083c90112003401082ab003a00d45b180710921005e00b8b6f16d20e0200bc0131f122dbc7cf8b6900a2016400181a7000a00046f9858f1b22071405b8a79091e294433889bf004a0dfc06081d7066e0fec12f88470142031c4ba819d09ae1e7c77b8017116e019c68f8d1d07ba040c120804c8027001c38a8b6d002613245b783fb018e2da2009c01316de09845b44013800e000c3f8885b0df205640548b6300922da2003c0050002014470f800716e2123c3bb804a800f2dc40018001000a001c0eb80c100261b2c0ce879e800f001400081d7000e22645b84007800a069c004803900a200047cf8b6b16da13740928f0d1dee075c060802d050e13ac70f8da316e21ddc25f86cb04f21c6406e8d9116c634740de8007133e04044f288b70162210414e816d014a054c0688391022e05640188079143a1f340b54059876a0002028c1a71bb9013e01c8eba809712fc68e810a80770e045b7403996e2000c002800101820efc5b780ff03ae0a1c01c825f09b20fec03a853d071a0904008807f0eea0bc423f8431085a0862014c003000a1c9c1b08774803f00044c1815b0891006e45b801680330014000828703ae138200bc009018602c40564015800a041c000401182960002004cf3900072da40008005003200e41438b710012075c0018077012601fc27084bb00ba0ac41e482448013001400180bd017228a2001c00501820014000801716e200640eb828704f200e40a48d1d01ae368c03d8d91133e377470f810b080a005400d8ef716d6080c07e89f312fe02442758b6f1f3e0cdc00188050802013c11782f11d4a038c1c888910f02043c2198f890275000e0008005002e2dc400c81d7050e09e40de80d70096004400a814916c6275c00489af123e13240018b6880372da4000800507a62dc425d82e70032075c1438039011213841eb82450fce0ac413c80b90006135c5b7401796e20014000801b16d6048c00b80190072075c14384bf01821b2c004848f04f21c640ce8635037a0ac400f89b50b162da425d825f048a138403f81a900060b742648029123d007e0008005003212fc5b189d316d9006e5b88001000a2db44e7801f16d2005c1e28019007202240eb8287097e2d8c2d78279056213841eb801b05ce0d2c01d401f800a030200dc00500022dbc0eb82870072017c270841f07f6087c11080df08f9005e00b808b16d9005e5b880050002231c00c84bf16c6005c39088c902fe2d8c2d7801b037a13945b640178002001400c81d7050e005c0de80c104f1005e000800516de006425f8b63002e007c09981370a01007e0008005002e2dbc26d89b1003212fc1e68097013e007c5b185af09ae231c26481d70fb205bc33d812b0626091440b81350986044a00fc00507922da200dc001000a00640eb8287018209e200bcb710fb214f41fd8b6e80072dc425d88c080032db40008b63028a00045b18b6510ce045c5b689db0c06014400183e305f6005c00d830f02d2118a00dc6eb16c9005e002800116c603045b28867022e039408a855b0d961c6450e400396da00045b18b6510ce014408b812902ba276c0b48151104e18ec31b813502bd00060028039002e006c0008b71050e053c00f800100062da200fc6bd11422dac0318b6880372dc40ce8b6f0a5a12ec5b4400196d22d940008059010e2db2000c0050032387c01c80170c5237c46ee8b7100ca064c6d18203148a25fc0c48d91038a29440488671117616dc0ce871900b23e7c5b780010a66) (ReplayFast.packedGroup 4 0x5b88001000a123c5b484bb16de0fec29e8051001e002402781a70006001c0028001001a2db409280191b46002c1018013029a29e42758015005200945b484bb07923a9c0088b6f07f63e7c26e8f0d04be134426b8017003600040d3800504be2da41e48b6f09ae091425d801107f614bc294877f123a02040bc8183005e1ca4021846f08d208da00dcef7012a03844f286dd10820a7409880c91d9e0d444c180d500be1494344801f117200ac524896f01061e1411e40178002075a00ac1a700020014001800d001e00e45b484bb0792004c0088b6d16de049400a8a5f00ae051c0c5801d007e05e400b82670b8a00dc0f3896f01d609ac0b28955060d006600d8005034e000403f8b6907922dbc12f84d7048a006200dcb6909762dbc1fd853c802300040d3800516de0fec12f8023090e2da47538a55079212ec171842500da01bc23c8035019601a41a4847f11ca132426d84d70522004c008800d000a069c02780090006001c00780330b7613ac01488c300b62db4092814d1b2207145288f9f09ba3c343948ef7011e224c05d868d0dba2104064829d01490046039801b00fe004200dc00500022da45b784bb014e0dfa007c00302320032001cb6d00062da41c08b6e80072da400780050006001c00680210e2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000090000000a0002000000004000020084004000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000090000000a0002000000004000020084004000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000090000000a0002000000004000020084004000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 86, 91, 101, 122, 157, 173, 175, 204, 207, 230, 234] 0x440000090000000a0002000000004000020084004000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j13.mp hpred)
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
