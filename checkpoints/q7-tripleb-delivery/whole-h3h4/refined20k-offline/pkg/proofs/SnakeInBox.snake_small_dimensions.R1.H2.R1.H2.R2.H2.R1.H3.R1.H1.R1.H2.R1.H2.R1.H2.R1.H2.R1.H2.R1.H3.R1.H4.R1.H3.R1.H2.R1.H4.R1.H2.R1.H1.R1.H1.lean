import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18c7112ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a815) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a23346288d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18628c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec59893) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12620c09803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x87)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446784f)) (.fork (leaf 0xde1b43584b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c457831) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639c71863)) (.fork (leaf 0x1a625449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bf)) (leaf 0x2023045f8a1)) (.fork (leaf 0xfa1742d81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b45282d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x1ea2d452895) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xd619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a224446889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x79072)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6584f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0x20220438861) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c456831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ae35469893)) (.fork (leaf 0xee1d439863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea394628a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822f45a89d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b7)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc21742d855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x15226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452895) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x13a26c4a81d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae34c63857)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc568a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10216d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x16224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1be17c2d857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5d03a)) (.fork (leaf 0x1622bc558a7) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e634c59873)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19e3346584b)) (.fork (leaf 0xda1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233448851)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x105145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x18e31461883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e460881)) (.fork (leaf 0x1da2c45682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be344678c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1c61cc35863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102a03) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1541a815)) (.fork (leaf 0x1822c457891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da374668cb)) (.fork (leaf 0xea19422825) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be3746d85b)) (.fork (leaf 0x14622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762d459833) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b3)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x15224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2cc52895) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2744d895) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x18620c21803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca29451825) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d432835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x5702e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3345686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x202304588a1)) (.fork (leaf 0xc21742a81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e478881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e88d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x1a228448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x2023c440871)) (.fork (leaf 0x17e2ec5989b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x20220430841) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762d459893) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2744a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17a2d45689d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bb)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1742d855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc78881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xe61ac33863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x19222424809)) (.fork (leaf 0x1622bc56891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1622bc4782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6584f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xea1b432845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043e861) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1da394668c5)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0x10615d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13e2744d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc32835) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xde14427847) (leaf 0x85)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0x10c163) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xce19431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43582d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6985b)) (.fork (leaf 0x14624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45582b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18ff1862e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1a433863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x13224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1cc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762cc5583b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac3184b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ca38c62865)) (.fork (leaf 0x16625c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x63e)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c63867)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235469895)) (.fork (leaf 0xf21d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15623445883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2944a835) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e434839) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x16228448889) (leaf 0x134838))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(finish h)⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f821) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc578ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1e638c39863)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346588d)) (.fork (leaf 0xda19422825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2844f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646a899)) (.fork (leaf 0x20220438841) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822f45689d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [49, 57, 113, 121] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b9)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1da2b45582d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722d41c835)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xe619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1822c4578ad) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x202384688a1)) (.fork (leaf 0x1a224447889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x6604c)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xd618c2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432825) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e879) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239462865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a899) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b234464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x104a07) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457831) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639471863)) (.fork (leaf 0x12e25449883) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b435865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346588d)) (.fork (leaf 0x1ca1d432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63746d89b)) (.fork (leaf 0x18622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b5)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ba2744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1762744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e3346588b)) (.fork (leaf 0xea1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16626c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e470881)) (.fork (leaf 0x1622b44682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233c658c7)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc54831) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca33462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1b432825) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2844f88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x12622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bd)) (leaf 0x2023045f8b9)) (.fork (leaf 0xba16c2a81d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc70881)) (.fork (leaf 0x1622b45288d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11e23445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20230440841)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232463889)) (.fork (leaf 0xd619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b875) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7506a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1b432825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c841) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde19c17827)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1da39452865)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d857) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2744d88b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xde1b435863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x106605408))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xba16c2a853)) (.fork (leaf 0x1722d454839) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c718a3)) (.fork (leaf 0x16625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xce19431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a4596427384e62ca21b8c8030fa10dbe120855686db1414598436b932e18bc3314369845e0d2441e88c486cf2c9408684d703210d9626b84d90e750d8611a877b0d7e1ada1afcb290512075413c4359964a1b5c39d4195832a2c921a7c79906910d364608bf311890d2e4ee89df04450d2646888cb045d0d1e22683458a8214021a1c545164d0cfe4ad833e86830d7c1b0822083d307a4494833f92be08ba19ec6d713be1ada19dcb250e8a2f7439f4339964e150c04a823e86672e2c3cb432b8a861402194c833147627ea193c35b06b20882191cb2704922dc412241e9965a24940f489288643400c809429f853e38da18fc29f1c690c7614f8e32861b0a7c718430b853e38ba132c2651a850c261328d40860f099469f430584ca34f2181c2651a7509ae1358d34860309ac69942ff84d634c217ec26b1a5d0bde1358d2c84fb09f468942f384fa3442177c27d1a1d0b9613e8d0c85c709f468542dd8016340a16dc2b719650b6615b8cb085ab0adc65742d1856e32b2167c28f19190a8e1518c7c859b0a8c63d42ad855a31ba15cc2ad18d90a0662f82b905023142165c2b91899022e58d808a85932b844248a28858f0d5411042c58daa1d0a161c69d0d3e2cf2160c831147627f215fc8311476218215ec2330bee23dc2f542af9c9e212c728429f9c560004716419183222c92148cc85190e0a2e3008b2c812f025c593427d9a0e08d4684426b9a5234ac087c6d9164a043c59342679a2a2da468b42659a6e08e469c40c999ea33cc5b18ccc8017002c6708cf080170af406482b7196a0acc65382af19260a8c641826b04ce09f4145829104ca002c808900f1825002e0058c2084cb09946174291852230e2145c28b188d09f613e8c5684cf099c633426b853e31d2064c2b705660a3c15182ad1992332c65c8cb31946329464b8c8f18fa31bc15f828104d6313c6288c4b187e032461e42bf98be19ec62d42bd856e0acc1478cdd19be333415d8cc5196632946468c8516ae321a15dcccd196e2d8465c42b9857230ec1188c3c857309ac61f42b7995208dc65542b3851e0abc648428f85660adc147828104d631846318c5b189e31446258c3f018e30f215bc2ad18e10ace1518c7e855f0abc156829f18e50abe1518c80855b31a40018c6a854731dc1198c78853f099c1478c6484cf09f41338c5484fb0a2c13e8c4485170a441458c3685230a4414f900f201a304214fc00b183d0a461328c2c851f099c1408c5284cf09f41338c4284fb0a2c13e8c3485170a2c147900d2016303a147c00b18390a2e1328c2a8503099c1358c4084cf09f41338c3284fb09f4140900b20123032140c00b183509f61328c2884d7099c618826b04fa401c8028c0884fb002c60b426b84ca3092133c26704d640248038c0a84d7002c60c4267984e099658f8c2280172c6c60a400980122eec005425980122ee4005424180122edc005423d80122ed4005423b80122ea4005400780122e3c0054005800a2d340034239800a2d2c0034237800a2d240034003800a2d1c003400180022d14001423580022d0c001423380022d04001423180022cfc001422f96422c7459c422d963e2c6c59b4223963a2c8459a422196362c7c599421380162c64004421180162c5c004420b80162c4c0044207960a002a102cb030015080e57d800a84032b9400541f994fa002a0fbc9c9001507d642f800683e7217400341ef90b6001a0f6c859000d07a642b80068363215400341af90a6001a0d6c851000d06ae42780068353213400341a7903e000a0c9c81d000505f640c800282f3205400541699022002a0b3c6eb000d0596374800682c71b9c00341618dca001a0afc6e3000d0576370800682af1b74003414f8db6001a0a5c6b50005051e359800282871abc00141278d5a000a092c6ab0005048e30d800682431864003411f8c2e001a08ec615000d046e30980068233184400341178c1e001a08ac60d000d044e30580068223182400341058bd2000a07dc5e5000503e62f1800281d7177c00140e98bba000a073c5db000503962eb800681c7175400340e18ba6001a06fc5d1000d03762e7800681b7173400340d98b96001a06bc5c7000d032e2e280068193164400140c78b1e000a061c0070b1a0012060c0070b160012058c0070b120012057c0070b0e0012056c0070b0a0012055c0070b060012054c0030b020002053c0030afe0002052c0030afa0002051c0030af60002050c0030af2000204fc565001102762af80088137157400440998aa20022047c4ed001102262758008810b13a40044083886a0022040c30d000901f6183800480f70c0c002407786020012037c2d1000101b6166800080d70afc004406985760022033c2b900110196092800480c7048c00240618242001202fc11f0009017608e800480b7045c0024059822a001202bc0eb00010156073800080a70394000404581c6000201dc0e1000100de05780048067029c002403181460012017c0a1000900b602f80048057016c002402980620002012c005004a001a010c0050042001a00fc005003e001a00dc0050036001a00bc001002e000a00ac001002a000a009c0010026000a008c0010022000a007c001001e000a006c001001a000a013cb2300472cb400ecb2b1346297c41a85ab00332cac4458bf71111) (q (ReplayFast.packedGroup 6 0x17b64498b2a8bd3224459545e7846a03b22f2c23300e100d61188034825308e409444af895e2cba259c4b3165d12c62588b2e8bc708d435b424384862c9a122c245164d091e1238b26896f12dc59745e191122caa2efc88b1655177612c8b008bb7223c59545d9955e2cc22ebcab3166117560048b088ba72aac59845d18faa2ca22e7cab5166117365588b308b972ab459845038a062cc213cc279165109ee13d8b288b9308cc2f545c78fae2ca22e2c7d1165115a63e68b2885df00242b442d585de0b5467e85af99e61a5c67a45a596521f3c5f187d28b3f1f8c2ff86668827104c4c883fe875f16ac1d7459b95ee0fea045c28b011516666be87511afd165e22282208b2b08c443385bf0b35164e5928749058916464b58973167912d625a8b2e8acf159c62e45578aae3f5a2c7c5571fa90a461488c888aa3154464c458d826e04fc163458b965a20d44d289248b131cf45924587911a2caa2c2c21b16d6087a2c1cb2d08262cac41a892c8b033bd44b08ef68aff16b4448457d8ebe06ec1178005045915ee70882ab1c1d15e66f185779b7e371a2bacea311a63a922b9c96d167915c61fd8b5f080915be40187cc8adb18e43e6456b86821432298c3490a6208ba0ccc199164911d64ae895916790d161a28b3087632c9c125824685e72ca409d828704f50b7626f813109710b662d1888a8557202459482ab164d0b3e594828d04e907960f381e504410aee1d88b30856f04ec13a42b381fe11d2147c0ff052a05b213ec6c10d8a0a5401e816c84d72cac06d80e31111099e118859a84cb23dc47982228017099c179826504d60a8c693827d05b20b3c005828f05660adc6818d0505760b7465c8cf50c86321a16ecc8d194a0b7465c8cf50cde325a16eccb3193e32c46638cd919c233b2167c2cf19820b740648cd485b30b7406482d919b233bc0058d0485e7154c6a842679ace359417982671aa90bce1518d2306020c24156c5531a9d0a8e179856b055a33bc15182d919b515ae68082d5855a338467442ad8546335c66a82bb050232f2151c281059e330a140c2d50ad615b415182ad0ace0a022b6c291191515ae2a88c9a8acf31642e18c5a8acb38740038e1e8ac339740028e5e8abf39ac59588691cd9157679789c71e6115665958fa914c23e9a2abcfd309c23f422aacff304b23fd216dcffb00123ff216cc2cf198e0b6c2a882b319450b3e16c855505220b3a2aac551193d154e6a28d4702822cba11fc23f164d098e6e982631ba9154664a8097192d153e74e8eb11d6615167518ea51d2e2e6c74740438b5a2c6c021453d965621b44cb85a1111514e611b822c86230bd418882d28a6320bc449452f9342266c59e452d8b6e08ba294c8fd0bea17aa293c10f012e08fa291c61d0c3e088a290c3590445147e2fd823311fa180c1d240e5964a1cfc0ab80e5045d146e4fe8bef13fd145e08b81210d051446282879b06f5141e4918b2c82af2c9423981570e7d14163ce87a1069113e6049822c89df3bd477b8975165913b60dd816a89d72cc45558bfd15650b1e1a882c68493092459344e98a0e2cc2272c8030d0101ee1dc807b077d04f609e86fd1651138e592814f02be1cf2270cac90a422cc226cc6850226134e348822e89a307240e5822089972b144e78ab4899304c4263c0f7033a05ca25dc24d01ee087a256c10b047d12760e58070893702cc05b82208933115c22a8220892f12f42618b3a89272cb441a899111ea2b14241448d965a24a45f7892a82271a140898680890724945964481849e08b223fc6a50d4e2cf223eca3d147228dc51d822f0d421a8c59e447b9f0e28fc7c441f792e225dc117417982f207dc59e447792e225b44bb822f0eb22cf223ac21916a60872239c73b164911be59784b5173212ba1c9c5430725096e6e9825b1ba911b62fa866288d721ac11144679fb2152c7ed446596521f9c232432d89aa0cb2232cb290de61884401838a832f2db40cb44619b06366222ccdd304a63752223c693087b1a541d9443793762632196c2fb06590eae3278645075610d65e2868a88672cbc22684d5081910c64968b2c88572124538837688532cbc226842389ae103213ac27516511066292821c882f28b45f98a30882b1b0435b440f965e12b45d584b0881b12b4597440995c20d2c516440382220464343423d9f7608f47de43f195e62c221f4cb8704e90f9e7c38f891492292c11743e3845e20bc49643e1955e2fa455a43cf9d8e3b721e6cf3d04763cfa1e2cfdd07890f2e4dd83c986a60fea1e3c44d0a010e461c88fe6878b0e447f243b7947228dc59e43b58de21b5c1b043b395ba2b5c59e4381900620341c08b268763142c5c28500875b0eb434343af8fce188433243ad97861a221d5c6450c9e1a1a1d4caf315ba201c58443a79456301c51743a58c3a17aa1d1c6c9045d0e860e68506873b17b4111439b8ee61ada1caca7909590e4e0e6850c87233f841208fe2871f17041c3438d8f021dfc111437f92120dfa1c5c7d117d21f5a1c4c68117a21a0a1c3c8030c421a021c2c7e70c42198a1c1cba307f90e0659481df04e50dfe48382228337066c592437d8e762f7c39e437b919a233c59e43798cc62f4433042579ba6095c6ea4377917e2fdc45e436b8fce0daa1bac9a316590dce41a8ac513f109de13b8b2883d3) (ReplayFast.packedGroup 6 0x1c0c25747cf826e08823e6c0970d011ece3ff8807076d1e76089868501c61d123ccc2a704fd039645e88c10356039237cc6fb0df2088a3cac5a304cd1e4e07881090bcd12761aa80b509391e46078812b0bcd1e2e593824f0126090a3c1cb2d0bee2b543b7477195aa20d44fd476f965a20d4362476d8bf61a3c333476b845e0d2441f88c68ed328044ff88310ecf1b2c117476593a2274c11147639056184a298c53116551d064e887408e4b02ec392474f851202ec0e3827e8e97088426880ec8e8b28ec51e822e8bd7180c2f54651905619423a1cb27048e2d6c1244197964a065c0ca4741905a194239fc4af16f612da2cbc4430b2d1cf615282b1167504be01e80b9025e00d239dc2f905a51cd659885430a021cce0f181e104411cb63ff87db0c211cae08385e68e5305ac5b9816c8e4f06740d0822c8e4b0a9c146812d04fd1c8e225851d0725127604a807909391c8614a80f102d91c7e31885c88e3b2694596471b86320c6c110471993ae276411147179086184a38ac99916551c4e78287119dd21c3e7658ed48d8b2cb44c884828d632ca437987e10ba11abe59487010c8215a22a8cf8b0aa11ab67b28f76861b3d44792830c8d573bec787469f9da23baa34eced11dc91a5e7548ebe8d1b39fc74945659cfe3a622afc5650abd19ee6ec8dee8cf337646fa457d89ce370a2bdcdad1b8515866d68dc886070c0c6cc42e385c635d22adcd591ae915661718d6e8aaf35646b7430b85fa1ac477e42fd85fa1abc77342fd85fa1ab476942fd859a1aac76042cd855e15ec75542af855e158474a42af855e0b3417e830b1c810abe1578e80859b1554166869f1c0d15562a9869d1be1154e2a686971bb51536273868d1b89139e273867b1b5d139e18186791b350c0e17b85531b090bde17183031ae10b8e17b82e31ab510be3ab81b30af90e6e37f89d3046a1b5c361839a85d710bc175404989ce0122174c54d05d107062ad81c085030a0436242b98502339415c855919f50bde14082f70aaa339a11ec23d0aad1ae611e86b88d6b1ad435c470d9f0a3e52385cf831f291c1e7c28f928e0b3e0c7c946fd9eba3dca37bcf5d1ee11bd678d831e8de33bcc78446ef9de23c22376cef31e0d1bae7788f068dd33b1c76f46e79d923b72372ce9f1d691b8e7508eb48dc33a8475b46df860e3a2a14fcdfb053d1b766fe829e8db7373c6f246d99ba2379a367cda51b71002e0058d908d8f002c6c746c599ca0bda140c6c5050232fa362ccbb19a50b6e7f582da86133fa416d43019fd63fba16acfe91fdd0a8e1518d7885970a8c6bb400b8546002c6bd42ad85963572151c6c5055a0c2418082d505463492362c2cb1ac51aee1658d5e85b73fb416d43919fbe0e422abcfcf0aad1ae67e685568b1f3f2c2c746b79f92163a11ecfa504791ad67d1823c8acf3e842b346b39f3e159a2a8cf9d0aa115767cd8550863f3cb418f431d9e560c721e6cf29079a157479b43cd879a3d12358cee30d5f3b3c356cebd0d573a9c2bdce910ac30abc73e43079c960c1a182ce4706090bfe72182fe8abf38fc17e42af8616157c2b08e3d055e394a2b0c5611cc1157e2af8e6e853f383414f42e59c160b92168ce0905a1159670282cc86171a7c18585651c0615ec70945658aca388234fcded0d3b375c34bcdc10d1b36ac33dcd970cf336042a9cd6d06070b8c6ab42f799f20ae2171c5590aa60c0c17b8d1919ee0b8a2a9c5531a91156667185559976333a148cc4b05210c86624829085b70c8416d85551ff10b6e16d900086430c842ac85551fed156616d8ffe847b08f47dc85591f5d08f611e8fc28acf159c7db85591f59159e11e8fc08aa315447da85591f55154611e8fbe863f0c7c2ae8f3a863f0f347a4431d863a157479c431d879a3d1a186c30d0aba3cd2186c3cd1e850c1e183830d055e396a186c5611cd10c1e2af8e76860b0c1418382af1cb10c1e2b08e66860b157c73a42ff85fe0c141578e56860b158473242ff8abe39ca17ec2fd05fe0abc72a42ff8ac2398a17ec55f1ce10a7e14f82fd0af6386a17ec5651c510b9618f82e50af63862172c5651c4d0b4618e82d10af6385a168c5651c490b3618682cd0af63852166c5651c450b2e165830705aa347c17f42cb8aa6353215cc2b9060a0bf41728d1a8573154c6a5429185a2154414882cd05720b2c2b3466f9f6229cc7d9447792ea11da076c235028a041c07645739dea3bdc27785728ca3000443788451045193e594813b059d17c65968ac50b0517ae11985f10bd501c6119807900e115b659488030ad9192e4e3897908010c460008310887f08d421f80f301d9191e5948af70ad914a611985288c3b08cc30e8528882b08d420a44cb84660254038449d8466127223fc4cb166111f651b8a3908fe11f21f8c23b12d62732004c00907e111b6313846c8797271c1e543a584660e921d4c00907510d76598835d06550afe00282be867b08d419e4347868e2cc2021c043165519163328bcb0cd5190e0b78b6502e10ed64ef83b487170e2c594461b8e7e2c92284c509166114062808b308a17142c5984619800e205a30bc741164918563a18b248c270004411424184822ba22b1c00510c1096612c85628c231f4c594460f8f9e2ca2306c92b1659182e4938b2c85a70004169460992522cb2300c23b1399))) (q (ReplayFast.packedGroup 6 0x20b456284309577211c3094ab581e22ace14a8216956321ac3b14aaf94e20b224dcc2230e3226e2555c86b0c252a9e01d80ed164d0dae2d5836a9547273c5708ab6951f0a640788a64951317b406f81ef045d18ce319884e950b2cc40ef832a837735f46bf81b3037608b2269c68f09a501760b6805d02dd2a0e10b805f04352a062e08684810302041164a7f8c4a199a4f2c13902d922ee67080c88f2b147445d46fb8c6a1bec2de879492cb2c94538835912ca0dda1b8c63906e108e611c822e93371c643b14839965a2b2c41c4891965a266c305466f8cde3e043868a151121278e31085c6913b19bc4f189e51d663b14756889c855b0c846b58b251aaa25141568d731b0d29f633788908deb278c37a430d93ca278c18645518cde15422aec66f0ab90f364f183cc8d770c8435d455f920a157a17fc90505fd154e19082910aa637d2182c90506091b7e48286de85970c841654a7b86420ab2171c29106420b8a151c32105450abe190890505220aba2bec321052215f22a6c3210522153217ec291120a0c8417e42cd85220c8448282cd1d7d156614883210ab1155619082910aa929e614883210aa637ba181c32105220c0a17bc32105220bda064c32105220322273c3210522139c6e446cf80161b3a35ac66f0d6908f6337823c8d7319bc35c45678cde159a359c66f0d651bf64f286fc8def279437b431d93c60c7218fc9e31e3a0c7a53bc9e51ea929d64f28f588c4f189c3158222935326a42ee4a6b8216179a534c221058e0be41dc4a6582da00b40b9456f8ade2ca252ec13b165d29665968223148620a42414a5582a2054c1104a5388b237823d1c0af0b6a13623cfc7a30f3e08ba527c42507f529361178745107e28ba525c28d027605b2524ca730819291e4228916948b182c5f58608948723ec47e82228213135c0848190929b2b144a64a41965e137c0a6840c933b264c4ce43db8b8229c445e43d387a60f6c59d43a19662150c1d04a35996e189465c4a1b8e8a273c20b4a19939e1d144ff4a1796520524153827a942b11ec7c74a11906608ba4e5cf8713963e22503c4af175e12c24fac9b51319021e043848293e701fc127821e93e304340cc49ef9d2e39e474149e187221adc1e289e093db271c3258405016a1c6a4f5c41710920edc5368a288d8f218c433822283f307e423b438387060ffa005c3210d8e002c4f3cd691289002e165800a93cb3d2c4ea8f4c8643345407f8d1685232cac14885ad064124164828b2a93c73c844b38f1e93c33fc416d485b90b62cb24efc5991aa9276e01e84c113af03f40b649cd965a17f44bb8506820b041407d8680809b013401c803493972954529822e9393107c20349bf9186055c1a449b9905627e231bc6330c6e088a4d8c03d006926b634380d70d0126ae595822f0ed220c40f985ec933f1a442d3885d1792199234ac6930d2a2cf241ccb2d107226762ff848293372f2c2184999845e16dc26c404b8072012c01a498b884a271c1a488e90ed525ee3fa85ab06f1259e4d58b2a86fb0df45924965908a088a3a4cb250e921b542c44073812201ca287c5350a1e143234dc69b0d322cf24b1cb2f0276258626084ae92ab0c4c4a9c4250ae125465628b2c913b3b0c76d8eed1139253e5958349045e20c42f6494d939e176246fc8df0bd9252e53988c091771504286482796520a9c45d42b9904e184a140c11902221a0a064c28101920ae24a4ce831d2d25166be81a51afd24de77a83df1ded185659286d51462059c30a49339ed23dea496c2d5061124ae6be875f1afd24a642583c2924f03f410b49258a3a14320fbcef503ee3bda491c11702221822490c431023a120a48bc8290c25076e0ed81dd044124560e881d3044124464608bf11185242e6be87571afd241671c88371c7523e641a8a0291d3271c472c5b70699227637887130dea3c5c37b831d1139237e5e085e891bb271c46dc5c1118123663658a3d13ed235e2fb822291ab178c11148c59dda3c0a039c0730bc920865978313104122ee0a48272915f135425b48a780a204ba451c0db01961a0a450c349045e20f4463489f8d86088a44ec7051eb2224444dcf6d11273dfc7c748918d6a1acc1c886b705aa0f14184488f81b2038c341488d9b62371a39fc73f165d222e2c38beb0bb5222659784d7104910ae2e0842a910317f449745c98be6172243bc9f902c6280213ccb2904e62dd413c48738b3a099a430c68b179e1a1242fc83501bf177c06f85ec87c72cb40f4833f0bfa0f8a42ec5a70d2219a242dc33f045e20bc3064859965e04ec42bcb2f098211ba42ac68f0c0a1a1a16ec4c105b9214e596883515aa120a410c821165d214659585ab14be177a427c6070b9121364d185ab0bfe1fd43314825965e052420648238b6a186c07086849043052426f840c8ff71f9c3fd481f965a17f43b7481d81c6037c332481b8d1e17e433348198e8a1da240bc7cd077120565968ad50b15204e28088118a862c9a407c0b501720882406ca73096109161218b6d0489202611187d504cd20060f181e10e351ff60ef87248ff71bcc3ec420184022cf23fbc16f16ce05d2211c13108451fce598854305751fbe381813b0ad11fae5628b3109c20e823eec1d903ae1c6a3edc5a104cd1f5e14c82870c211f5638086ff04451f4e39f8b250fa3) (q (ReplayFast.packedGroup 6 0x3fc4fd4c23975212c2610c223160a184a1b1c36307f5307e07a80ec85ef28d467085af05ed22ee51a88ba983b36cc6e38bb483db06a40f68ae8983726ec4644c1994ee3a6a60bcb2d134617fc2834aab91fe2aaa60ac0c1015e20fc609c74515d1304611080950771303e220835312492eb65d684e8981b1dcc3ba822296d711045b5460b965a141c5fd860a98172cb41ff83fb134a0d5c2184859965e110442c4c09965a26442184c038b4217a2600c1490f312fd65178bf514612fde07f80fd13f12fc60a2814d068110862108bef88160ffa5f5cb29050e2ca40ea82b693cb00f44f2423987b225c411c4be78b7e18b43ed4be396521f8c2d24be185a237746f94b87838e09ea12dc25b165910fe3ab8588879b042c21f42e594ea0f34190890505220c2c78a42d194ea0b4214fca750db2373414f8de10dbe37dc37282e5079e29dc3758e9b0dea3ac43828ec5170e29f22afca750abd2f7e53a82e48dbb29d436e4bdd94ea0a7a157ca75055d0b3653a82cc97b324841174bd795721a5209cc62302712f2e3118997131908e611c822c929713544a54bc985da0b4a02dc3bf077a271c42588c680b3016c02c8172942b3dd41838f7f0e1a29f450a427396520a9c13940e5937603925e3c4c109652f0e086849480630f0c01883b897830a1c3cc4bbd934616ac331489b86261b9e26f840e8a9f3a0c74e854f0dc23b143738ed90dd63bb437a8f030e0a2d1444d8a7c8fb318843f187d8923b1604770491b823a247448d8a88977713845638216977316ec5d04b41964a21c45a04bb7964a17044018156976b11646ee4bb38a3209625d8c91f123a27da5d4ca61165528ae5148c0314552a8e23d8f8c915f2b145514433965e22bc5bb843283d307a45964ba789aa1252320c7d108dd07a632081e896e32cb44ad8b70882b276420a477d84a2092c59d477b8ef61df41114a759c020a646ff42a394ea0a8c5bf8d7285470a8c6c54b7f9afa35fc6b58b7f1ad12e9675d83571d712e8631587da8c531c6446a42bd8c520af25cfc6cd106a29764fb8c0313f11f4652e87d116512e760e4845114d52e6e020829502e92e5e155827f172b071c5934b93880e10442058b3a972321b443948af889a22ba5c7c9fb17da27fa5c6c6310c6a088a5c5c1a3033e2cea5c3ced91f1e3bb47bf8f03168a2be25c2cd550ab6361c6c48945170735a42ab4b81944a3dd21f4cb2901760a3413bcb2907d209da5bdcb29050e245413a4b79905209943094799838e1e625baceff1e021604770869c957b2ca4144849b04e905f60be8b2d157a2b140d6864109052dc6419889096df2ca414480bb04e92b9e2fd868f0cd12846562874514322b9c3648a1096db113c2288b3696d72cc428e8b108db31b646df8dca96d312642804b67958e27e25b1c99111ea26325acc6650232198a103c1d504fd08061038200959f004400b82c705ea205e21283b88f670d44527479d8f661e7237ec3b7167a2b3c4fd46f78a86205a18fc31f0df90bfe18f86f685a30b4417f42cb8596362a53ac2a31b191bf653a86fc860f29d47b74305860a24141838e8c967f0c147444a77860a3a1a1e6c3cd14ed0c7678c831c966f02f459f475d965a07dc3ae87590ae52c6e0568b369337029c4cd41f982ce07e256fc289017605243cc4aa791ea2b7a523c9a316b1014e0298aa693c72ca440189e28f4702b43d1494d90c6291a084c145021123a64a68b3091bb109446e4813884a23a2211c423165d1f4e3e98b2e8ef31ddc598877910251cb63968b288e3f1dd42fb871e8f2704ac3c94aad9662240e56289cf155919464e886508aff15fc5954633920618ca581cb03165129165228b2c9117077405e83550995180e4458b2a8bdf1dd430185ef0e3d1d0647987409517138454584e885c320dc58d82e085bf20dc58d82de8ab71aec2ad45cf95c2173a5b0c44f08a208825aec7770b952b7e57b8ade96b317fc5a64b578b4e17a25aac49905a52d4e5628b30969b20d456a892e969720d45954b49966223bc570894c968f08c41114b459e2e0c725a1c5c108e52d062df80e4967f02fc1104b3991de2cc259bc7450d9627ea59ac6c30bc52cce51d884114590e962fa83a4889311242258220964702f42f24851906a214237ac6f50ded279e73d8e8286070bdc181846113cd2c8677f8b1f94ee3c4c1e64245848a2c9a58ec667177a19a258cca150d652c5e56885dc962b15d45954b139d462e6c75246ab8d560c32235c86d08d52c465988503174a142246dc9bb11b521a64dd8680827326ec4c9898c826b04d409c8220843b21a45954033842e00cc10e4b0f9b8e3772586c0bd0e352676359889b94ea226a12dcacb1339095e12d825716751206126848096172c9436a8a71161316245f18616960f1b244fc4b0591fe240c1114b0384f62d741394b01939e1d145184aff95c211fa57ec44f0e7500d6110849b006912b6593854909590dc61b88b288f3f374c3cf8dd483730a340b741b5836a06e459d4afb9e063e3c78b8f7f063a2be653a8f6c8fcb1f9452d85dc8c8317ec117463f8c8218fc1114af1877e2e4c1de4837906e2caa494c84712512bae42582fb15d328cc5ee8a2c95cf2b144e78ad895cb1f8c2ff866295bf1ddc5658ab695b327ec5ec8a00959325dc3a28ac380060f641164abd965a) (ReplayFast.packedGroup 6 0xab4634458f970a31a2296ceaf18d9145638f85ef012e0d2451a805b10960ee452289c712e214b446043c5822e24ba180cb251ad6251415742db847a15741c8858f06020f1416d41b5836a08b2262c4c50a2a104414e8258825704ac6224d09905e232c2f44d078d2a19aa67fccff0abd1fde3fb817501fe27e20d7c83f035e28ca0d8c83f146a07bc0d8892e9a0b33346aa8ce10b5e0c0a681ca3b107e28ca282c12b0a091d9e3b3851a975b2cc40ef8bac93c3030c05780c114991c367bf870d08f62782680c3071efd33fe668867a99fb21141ed4cdf89a60eb206dc0db0cc5126e6aa8b251ad6251466f42cf9652126c1674cfb965202ec1674c559d2e339a018cc2f0062315267cc91504fd2ed65938bb499ef3bd477b8cbd87aa0f7459d4c619d1e15d465e43b1966214fc63041af83e606ba152cb27054a0ec2678cdf717bd08e61ef823899df361c6344c11858e3042676c5130a1933ae2178d7e99d32cdc13a4ce79d5a31b2672ca39146e200c2e086850226338e161874499bf155c230403783ae0764110402f805e00dc5784cdd86a6254a66dca7705a20c3266cc227043d180e4d1860299af04844974b658b4e1d1257dceb10dd6319c37a8ed90e0a3bb457d421984322d9410d4cd588c236ca273cce10b5e139a669c31f163e0c2a459c80316850e1e2128325116622b41dc8097070d3346230857a999f3bd477b8937047125de2c783c48893150c224423992ee08e2665c4f5042d3326223868a998f15ec61b4cc59dfe3a5c661cee919833ab46368ed48453089c11483b899072b1464149238d1e248c3454cbf8b6a162265ece9711392bee57d8a7c89f30f0c1df82f109f132ee6f982d081030f0c018808080eb0254265807b00ea08b265ccccd19c216bc2be49e19f1e1acc4f04cb785ea0b4a233c7e308cd2ece29a851309d10a5e14b8bb2924b2cdc13f4449889224922aac5550abd224e3828af9112629f265ac84b0771180e1a486029967169c2c34cb1906a2b144904caf8b72186a656c1f508612dd676b8ee916ea3b2a133cb8d044616f4133450583c231121a7c505069d2e462d98b909957181c38f4ca9900615bc5f285c4994f2e340894ca588220962651c411167532563468696835306b40d4843097df107c5f74b5d96622b2c5ae4ba3992e2e8c64a4ca1821e0df264fc0f50bcd0ae641d82b886570d4c195473d8e7a08fa64ecb29181a2f8a64dc8350a0d3266117874502be146a4e1cd6913862c9206dc0db0ccd325e4b3899307f9270e2ac89c2992b259c4c983fe905b0a8413f4717905a1c5a631c5ff18c5324e0c18642992327144d983b6991f2ca40e38a16925b08f42c7892c991b24dc1168c8b9dea0f6477b4c8983ae31ba457c8ef115d270e23089df060517564e185d4990f02bc4cc4c85846e1c9a561cef51dee24dc56181f6990720d42414c81906630e263fc82d108a184a63ecc5d18f72dc40f44c79905a120a0d7c1af14691d5e3ab875f045d2e760788b9c98ef200c1664c7596e231740f48c7389a61e8c2da8bcf979e1a2a638c9b7131931be07885e698c30d4c15d46038c06169c2984a4f86ae23d45274a599346296258ecb1d0cd2310e2d6816c974b3184117428396520a0c150827a949703cc5254aa39dea0f5477b462d8c5a16843314a75835a28ba51ac8c3178a231a50ac5bd0fb50a461488eca925b0e441e2892c920b3dd47bd8aa28d6f1adc1e2467789a619dc0ab454f86a62552233c5ff109a31940b6432185320a1c307430d974a119c2a7430b88ce2852181cc43146a0c0a172cba5188628d41724291974a28d46218a75061a2414148832106163c3a14fcba508ce0a7a337c4670cdd22765d28467113929f62338a7c8d2f2e9434b4553946a310c2a946e9974a1ba21e7cba5079d0b8e51a82e28afb28d4621857c8a9b28d4621854c85fb2e946218a3514ea0bf22acca350ab1155651a8c430aa929e651a8c4314f1032651a80c888c3310c23044e7988628d427346cf98861b3a005cc43001636946dd439188ce0e421e2c467078931b65d28ec298d7310c6d04c6998863672633cba51d8902460488075164531964d185ad0cc5318e4d1885298c320fc3b58bc5118510d621a8686971327042de88bc8a232124519434f8a220d3c1bd450b9662142c5c4850298bf1884269866c98bb1b5451e8bf498b703cc2f341018202179a166c621138221544cc42af98862e9451a82af0d2e2c4c16649e188ce1ae44f0472583b61c9262cc4591b79315e0038b3a98ab0f441164b678d862d9a629cc43146a1564230894484bb097459d45b18b6221ca33cc67905a111c62708471106a2802628c91b1811313e4dd8a80885b10b41774c4d964e04343a14c4b82260392624c83518112c4e5898e8e88cf119c5934c479b9a15e2335c667177e19aa622c0f30e55310e6c981cf1b29294e5938dbf1b96294a0e7c1cf164d31065988c3f86a6150c5d64c3d938e15c25d6cb31175a140261dc4810b09300e59589a31805303e2a18c0e98531704614487195f23dfa437c86f10e2088a61cca3b14011f3e09f87ce986f19ec2af4c358b2e29542574c3394762b62618c83f118530be1e08b5b078506ae0d581f315d130b66d484591b622c3a615c1ad03ea2ba2614c9c7084a29c441f8ae903e622fa613c16d184b)))) (q (q (ReplayFast.packedGroup 6 0x212c49e8d4b0c2e30424dfcb29166e2faa445cb25043a1c6c04a84cb11160fb459485c11006266c425893d0771266e592899b0faa26fa662cad5106a17f44908815148a045c09085c10d161a0c31d864a985b145c1408a44984324845448430923702b42a941b587b206d228dc23504462d1a1e2cb2f078a146c48d8adb964e115422b880f093e129409888e51557127424c48e5807a324c4d844378c7210da3b5c3490ed6239248dc51b16562cbc1e288650262264441a8b27039a355c2a18353093a350c15d83930e36320c21889cf123612ba311c0f102f605ca28dcb2b18c62cbc1e28f9916562c9c555883509ae27542208a7309be04c431181cd1ab6115c28d854306a61fac4638ee11d1e15d46aa8a7b0546251445d855b19de36dc6d48db11b9a15e400586d908aa34dc6f48cf1060a1b947b0845910ca13742678ecb079e36fc6168d5102722cfc57b8af515de3a6c7e383a117663ac428c8c6b0bde3bb468286eb1e0615ec17f8c3710163a1456d4aab8262356c5554adb998a0c72463ca57146e280228dc865132220d44da88491a32231c57a8aef119a23446a28a2f14660d0c56d8c4506f60d243ef8d13029e2e3c28d8a8b110a0d0423682311841356e59482a7170d35665ba831c9aaf03c40764d5383e207ac2334d4f8fbe199a625cb25100626ec6254b4f964a200c5a74d4d96520fa609d83e89a6b271c5b14be7967e3a6a558c03f0c85235621786429193210c3ea423984720efa450ca5b06f522064af8880912b0d2445085b9122121ce594813b0db9216e1db8b3d14ae27f2328c7d511a9178e11988730faa088c07f85e28c2f04fc25744778eca2ac411143c5878a2cbc5958b271a9e19444328b25132220d45398aab13aa115c220847710ca264441a89b51092311462e885b0692232223bc3530a861fac624876f124217d43ea8be704461b5c53a80ad0b4e23442dc898b112a11cc30b8a5714b6236c402847718fb0c946174a758e8a29d45c74aab90ca0d4c3f98d4c94eb1d1436b8a7493ef0bfc69a485b906a26446228c5d18fa1d14117871f10b62fd442081ab0bea0d0c36b8aab13ee1faa6a8c4590cf234142bd4d4f975e21941d88d4d95ee04e26a5cba9098228044fc8163151135260038b3c988b17ec6224d459a1a2c5a669c745045e057c5c7491b975211c451e891a98db2ea429e492f8bf6257c4974b9d826e2e72190c321042d29d635e8a75045d18f61e78c6b18d90f165978b2902762c94595883517d618f405e80bf07f212642578963175214f44dd8b290276264441a8beb19a6075405e80bf07ee0aac3d184991a7a12bc5d48d451902280451e874509a617ec1e283ac9a8b1d946a24d4784461d9436189f89a8b17d43b74d4389c22b145884d418d7a178a693cde91a4d34fe3f98b269a7b138456285029a77088c11884988a232b842884d3985aa0c2262bc6f50e26315a69bcb37178134d618e880a9a672cdc1e54d279aaa29ec1518da91b6a36c46e6857919e229dc74d800b0db21b7c37283cf113a0a7c74b893719163a0c0dd8d26968f17d424149f7968e0d020b3c16713ed34c63a98755167933664d185a115c92c8e66c8b2293c71f8c4f14d2f8192155a696ce9b1a573ac46354d2986820d12693ccbb08c2348253ecc370ac91c3e7e38cdb0dda1bd43828a7d1f1e3dfc57c8b451e063bbc38741b587be0f540da4d259cf23022691ccdb1dd934866d48db10ac22ed21b7c51306dd347e7778f02836f35f40db8d7e981315942ba8ce6979b36a453cc54d186e316453c460d932230245e6860c8487090c131c097071d09766e98dd504c60972675cceb1af934766be87571afd33a621283c898cf170c3404b7996520a1c6448ce8942b21ac0548b788c3f219c30f8a148dbb2ca40ea8b6e860b1b741824bdd97ba0c1236fc6dd0dbd0e465ee86de85ab0e4416a46e998ce1ba266dcc671db531ae6338ed885970b2c63542a3854631aa5efcdf917bd31a66c48c688a97152c5934cb199b62c9a224c1cd089130d661a8b2e82fb064c0be46038c062caa02dcaf100b52da65b48b309907320c5964bb397662cc2654cca9165131fe4e88c7e91db32c4596471791da1c5a5f3c86d17cd11c65308470981f07346074bb98e022ee258dcb2b175220d400c489b91362cba56fc0b11635266e051899a8a0b071c56f445b93aa116a225c44b0a09318e6318b2c8df7219c37d405380aa014a084c109164931ce6398b2696eb2dd45964c1d983a2c9a33dc0ff14d5157e33d855e9a37044c1a44d19932227d266dcdbf14a630746fb8df317be336a68bc5b50d0921ce0ec8079042d16ce2d988729a2b13842c54d13947a1b4c5fa4d1188fa18041db4d0f8a3a140a58bc47d0e8a17ec33549a7934e2c5a5e0c12d178129e653c855e9a1b1fb43ef83b69a17377433c4c739b7e307238fc33f0e8a1c7c1174553815e31ca168c55305a12e1e5948287170d334e594828703aa09ea5e7c4d3179e1362464c5b91191249e28e892698db1bac77686f51e06315e5a2880b9eea3d8423d88928bab202c2ea4a4798ba0cfc5234c4592be18325c2c4610ac119ee2be84590cf52d3e2dd8472925b2d1466948c18d66157449642db95f23da47bf8f7b1f1e3e3435982da8e3f210441985628bdf2a8c62b857282e305cc5a78170855b) (q (ReplayFast.packedGroup 6 0x2c7c37887131ed21bd45a28af90cdd1c8e2ba8e7a8e4330dc326470f965639e42ba8e831d621ba4630464d9dc22cac73c864d1812348c37745538982154a34bcf61165639e4604855d19b62dd477686f10e2627da326cb2b1cf230242ae8cdb16ea3bb4389892c8aa70a1c2a946418d2a0eb2316cb4b0bbd188e58b8a008c2f110442b45ef84de02fc5b4430f861e32da0fcc90b125607e22dfc62d04c9157674785751929154e07e81728a573bdc1ee85ee8a432cac4d185a10031146e0f4882f1121145614a89d68a17189c5f144cb8632110c25744a9922a2af2253c5c110d112863eb8a64891b2dd458f442b8a563292001cb2500061d7c0df43df8a860c9c28643d586f2169c5d243c595ee10da184c40b13910b5640188650c7226ec46d85c11a3507ee2708acb0a1506c610e84ae80132cbc59583c500123e640fd845508ae2c9c69b8de91aaa29ec151800b128a2b6c66688bb0ab633bc6db86d9134609ac2208f6113aa135c23d84df0aea3dd47478f0b106a29cc2a183530fd6338468281b10b5e36cc6908dcd0af22f7c65d8305167e1b9474d8eb10dd20b547708581109227040d4892f06ee35ac2db8bcd0e8a3a142888e9719ce1c3a16ac4df0aea3a3c6aa8a7b0546251456d88bb0ab633bc6db845508ae34146d98dcd0af2002c36c8a73106a275413584d708822c9c1a985430fd606c46908bdf060a1b9469b8de919762cfc74d8eb10dd236a422c8f6108f63dd47858dbf0af630dc7428e9719ce336c77686f10e261bd45a2870515f23dfc7c786b3047a0b5418489770aba3e347bd8f69163e2dd434b8e790d1907ee597800916562c9c4d181cd1aae20d42a183531a860aec2868921139e07ec39f8b1b16ca11c21d5c92f0e890ce624e8b2683f7150c0e6813109421c6c04a824503f607fc0b9817b03020ce21c3c1cd1aae04c46ad88350a860d4c6078d43093a0aec286871b139e144c28c873f0ae2231c2388ba9138e107c51c8bf7092e2e2c1d48007173614bc58d436591a2244406585e886871c6c40784ca8623188c3c8403990c6219c6a3400996562cbc5398b2500122ebc253849f164e0c444ea8c5d04d6115c40186210aa63174523833f1006268c0e6883518f6311424684e1159a2b44117871f0516001447081ab11c608641a18ae3049e094c24087eb167a1a541a087df0c3200e446a4311965e0024595826b164e2754539854306a60c444d188350fd6120c2fa8b25100617044a683870faa2ee4290431184d60d4c2a187eb13aa18844d1894d164a170440188351246120c2fa87d50c9a0d6436341b18c42268c56f85ff0fc6267c572876d045e206443d81b085a7212c04b83bc84d7115c115c455137d06a64e0842a818b1704089409f91920dda004cb27165620d4597854306a61fac0d48009165e06a459383c506a6150c3f58b25165629cc6a68955013e2c9453984a9094220040628b250b8220046a68b2504560c641a9831b0e6a273c4aa8b250736087463f83530a861fac41a8365046617dc65585150e361c8c56f422b852a127438d8c8901e2043c4f98173085e2c2204fc571138e027c2e0880306ee212c1698c2d06a615c420f89c71a9a150c3f58b25106a08ac1a989550ae2271c59285c106ee21146a685430fd60e6c5c6826b0d8e17dc40a88530706268405c880f0e6a04dc0f089cf075212bc2868ce508e109ae41a83ab0fe508ae14a81cd181e0e4c15d849d0a32273c1d583a904d60a2c115861684d720d42c584830706268443c863b19ca2802004c9a30a361c844d183530a861fac41a89210a36268c1a985430fd62c9441a8a7318c62244241828b0bea07346078393057614644e788c70b7e136c18884250c420f7c5d4847114721d1400185a704d6178432288e705321fb43ef8b3d076608ac25d880500120f5449c84f887bf0d4c31084250a860aec4e781cd0fd611bc320813b027e04dc110809510060e2c63a82990fda1f7c1dc8af10976212c1ef8ac912da0ecc57445bf939e2c944a687d50b7e1934363880306b11c86594813b03be2a14257850d139e11c4390874512411c864d185a7163516fe2df85b914ea088a326cb250faa1704401835906c9146e4d183530a861fac41a8a7309522e6432689a306a6150c3f588351242087463f831906a60c6c39a8801043a268c2a187eb164a20d44488483051617d43ea888b0c36146a326c92116520c641a9831b0e6a20044d185430fd620d4631889109060a2c2fa82f316f20a1c44582250076087a30dc5bf1741185e3e784ae845712f45d4877d17ee087a062c23706a635342a187eb106a248438e85c1100630b466289c7138227b43258c8901e21c84062829500b2299410f822d045601ea1d5c9cf164a271c4c588dd147a1b542e08803075228c42c484e315ae1d4c4508a0286cb2e3459287d504462edc2d881f986922e920d4cb27078a0d4c2a187eb165620d45978a7309aa268c0e683b1181e2e74448892109060a2c2fa888b15fa26fc59284d50b821fac41a89a3090624844488a73100618840fc89c706ee1a143d181a90c9a08bc58d87d3176d07e63108b25100613542e085f513461fac41a8a7307f62cdc30b886310ce1b1c3ea838d0e320d9430d85c70ad204943f683ab15e62e3c04b894103f20efa30bcb25100617045dc899b0e32) (ReplayFast.packedGroup 6 0x1d1447484e7118e2c9c6df89fb0a96307407f8bdf00a6287c51184470a6228d2029cf7510f232ec6f487bf03b60a9c2bf80ed00a6129411f8191012e170c664457f863234da1d9c161124a2fa44748aed15e62bdc5f48ac503fa24945928b2f0262118c2308f99152215fc4d188350b4e199435286a7118e0eca2bfcb57139615d47478fc51aaa29ec1518b25128a35ac6b98cef1b6e22ec24d8db31b9a15e441a8f6102623c2c00586d909ae3dd45a48b650e8a36fc4fd8c1d01fe2f7c18286e50afe16b40b6887919760a1c6f4457f906a231c4d184470cc914c6442866489cf27e450081630a6111864d18835164a2cbc09884df0626103425889d514c2280458b881d0b4e17820b0cd55164a35ac4a28b2f158a07f466688bb093624942318fc514f635cc6778db313462bdc7858f9915e62bb454e8a9319c2139c434864d134616bc4778ee11aaa29ec1518b25128a35ac6b98cef1b6e22ec24d8db31b9a15e441a8f610262002c36c821d06263a3c73c85750dbe1b9423089a3106a168460186630cca233c1a489130d2a29440b0824088c3290c5da8bdf14ee3a6c75886e908c2268c46783490d7a2e3c1b98a51110a2902230c5ed0afe298463a80ff0d8605b463d82871d0637a4230866e98eb268c4348b17171d19365928b2f02622d5c53984d71a0619325abcb65096121e67478b3f10f1290634a866482c305844fd46a1965e113c2114463934620d45798aed015617ec31084630cce2a74549811f0d42048435188c71a8a2902492c9a3106a2b1455089250c42118a492caa1152a2a7c0fe8ac5164a2cbc0988af315da2d5c31089a3124a298458d8c810b4e1932492c94d165e04c463a89a3106a2cbc539880d096a087418d849904661c844924c759346340c434864c96cb268c41a8a6116362d945004b57906a2cbc21484d7089a087425a8a6113f228040b18602924b2c5c50d864d13f6232c0928c0304451c864688b568c9b20d458b8a1b045e119e0a789fa83fb07f41b28fc488c717ec66b866686cb2cbc188cc0f164d07f65928af7196e07f459784c10e7e04c45938c7517d2132c44d8f0b1f3211045a48445164a22ec24d89451ad6355469b84591bd215d47478a7b054635cc6778db71b6637342bc800b0db239e436f86e519e229dc74d8eb10dd236fc60e8cbb0c9907f63108b25165e04c457b889b0aea3a3c6aa8a7b054625146b58d7319de36dc65b8ccd1176126c6d98dcd0af2002c36c8e790dbe1b945f480fd062237a46788a771d363ac4374821d098231d47858f9915e62bb42318c650c8605b41b28d5303fa374c23384411692338427385af176a31ec6df864d9d0632e43904467965e04c425a817b03021d0a1b2ce791f322cbc1b244639cf23e6459785ff06cb348465d8e8306ca29cc25a84411692118432643659346273c41a84610c9a0d9458b851086232cbc18d81310982132c3e582870aa62454233816d18ca0a2c10b8463096a06041888924996f2cbc592813113b613042658c7f164d329605785a718bd31fe24e8ada98f7333459289451ad6355465d82d11bd20a1c2334957938218144ab4c619dc2318256dc59715b531d6597843909ae12d2638ce790ab931662fd86608f072cb447b878298af21143b14c1f8532275a603c3bf138e22f24edc29513b5065e0d0804f032d15362608b2e88c336a45938dbf08b2331a168c8bb0d7635cc677855708c234846d4854d05a2316433c4bfb9656297c3164661934616ac33047fb96622b145fd44bf829212c2215c8030ff50a6e25f829b08552fee38c85ca97f323ac6384bcd839a2c9a5e3c83318652ebe1c685ca861f0d441874ba1879e1baa5cfc4990fe52cd636089d313f10c76009801708ae0c723f4c35d164d0cd624083350ef9097e3f4825e961f203c1fe42d985b23082566c8eb159a257462449ff88ca35aa0f9cb2b106a07ca42fc85f1655214659589a310a22caa322cad50c890e8e3a289ff19020e8a322ca5f173d10b62a3842c83e72cac0f985ab0c892c26598877715961732583c097159d2bfe0e48c1e8d071a245e9868295b708842688c1e95b3297c36089d906e52af615582a71579097e4d0825e95832cc44778afe83e72cac2d589a3158a297c56c8b070bc207cc269425f95da2b042ee421584be085255ec7e70c420e2a544c8eb110129d6017822c948f04c45e34a4184822cf2488c46b1511237e0a6891084c3237c595425f84c2097c11649f783ae1e4a4f6c94519dd27767cc86b283b3076403849bf85d21072447c88f0bc114ee29d8b3a93370e8459342d996562fec47b826508d60b621b6c1cd0a860db24a9cb07184124f651b8a3919c524e656a8d46925b36c45878cba863b137c520891108190b6e7708b750e262c7c18e82da9223051411048e7884a101a471c8f506ae254a409c8d1102523864ee894c8b9b173460385ca848f2b543618b350bfe1f8c0878333048d236e3078bd30ba123563f1862f0c1d23266ee8bde9143203c4d8489d8faa186a445ca771a5921e674d882e90d3169c3488664905f3b84387462b8c563362246c40b083e1002185c48d061516fe4d185be90173d847708eed0de2315a402c47b1ec23dd444e880b1dc22d142c08f028faf2fe460b47d39d621ba23a9cecb0d3919be5958e791812157466d8b751dda))) (q (q (ReplayFast.packedGroup 6 0x28a614a80fd0a2a2dcc0b54a09965e1f3c46749cb8fc6199433385a70bf21d124d2c777158e1762497cac5080524965aa822083df2cc41a98bac835b06b40f788be91af0a646868c268fdf04c425844a1832e200c3f784a0919f2ea425741ed83da158a451cb290c422f8a2c7ccef0b32163a3e8c7d1095d227e4158aba911f212c42483bc8d5b29c4515433d8efe0cf22a8c6ad0aa10f767808b1e865f0cbc3be432181fe049c190424184a60902116cab1045906d61ee81b484b72cb447a825a89671c0c259481d90be08ba402c1310fde2c923c4ca61096515b659487d50ad9065e592813109be065a3a5c4df148d1cf653984d509be28a436b8b248e4b355415746f190ca2d8a353c4c114951a964ea849913f208c444f466f8d762c946b5864d9ae627b230cc5ff1326199a2f8c4c101fa1c9c09881708a4b269459542158a4a08522bfcba906e62caa2bccb2f02621304265440396622bdc47a85ca869f1c0c20641fd934624ba029c9cf00a6058e45d849a80a7058c5508b2f15ee01bc18985751cf23a3c02981fd1ec22b145928f0b1f322fa45798aed1aaa29ec151800b128a35ac6b98cef1b6e1b646d98dcd0af21b7c372834f1a422f7c53b8e9b1d621ba42018b26869f08742bf85ff134620d42d08c0311960d3c3cb86cb18bd15fe52182350e360ce2201ce7906320c6c18987250a5637a47ba84028a5712745ce871a82c72c9c57b8be9158a07f4029806f02c63b2c2ec8b2f062615d473c8e8f06320c6c41a8f61164a3c2c7cc8d5514f60a8c00589451ad635cc6778db70db21c946f483910dca0f3c2958af700de014c0fe81631d962cbc18985751d1e39e418c8b2506361c946f489451aaa29ec6b58d7319de0a8c6db8a5319e229dc74d8eb118d636fc530800b0db20e4437283cf1f8a3d840988f0b1f323384064849b183a32ec7418e9719ce3b5477786f10dea201426b84b508a214c624e871a8a5728041c388bb093636cc6e6857919e229dc74d8dbf183a100e65d8e831f8a11ec5a48c60870f283c7ba4259834200fc3fb4163965e2bdc037805303fa20d4562825914c2128c4fc8b2f01fe2c9418c831b02c509665978b2502620c6418d825906a6115c27f8499053f203c14ecb27012a01c212cc4b514e613745938387165d058e593849d0e95058608881171489057659784d7089a12d206ec0ad147a119c50d406f80a607f47b08ac515ee2cbc5f48af315da2c9406e8ee100de057454f8a9515420b4c2618411053a1cfc27a825882bb268c76581fd164a057439f8a61106a2b1421189cf140227e40b1847b1cf23dd47e28af717d23d8402980dd1dc201bc2ba8e8f1e163e6459789451aaa29ec6b58d7319de2c9c14f8b25158a07f402980dd15ee2fa47b08ee100de05745938b2f0e7e2c6c53088350846273c4fc80ff08f604c420684dd1cf23dd426184bd1f8a15d47478f0b1f32355453d82a3128a35ac6b98cef1b6e002c20f825719c2032424d8db30a0a2e6c6f4819f02c10a7e2b88357129a120c6108867053e22ec2ab84590a0a349a169c3530ae2271c5978131085220d420182d306a615c42138b2f026202e405a849914920e1c59342d3870626942c58921094a2984258873f101a13ec16989fb082e03fc0a7812502e2262c3638183046604bc24c42d3947a1d1449e83490b6e1a0c16988be894b20d432e801888070ecc1a98571084e271c41a8b2f118e11842c183830c7602e405a84990e7e29845008a390862291429787ff0806118e3a2893d0b6e1a12230c96d197a25d46a444478a563bd21d9cb2f0262133c1ccc4bd096105764ea8af717d22b140fe8f6100a60374770806f106a2c94597813102ba135c3508451096229845008a0f1412284c2ec83570ae2271c1bb85c3025e088419c415d83fa2b1457b8be91ec2014c06e8ee100de2cbc7cc8f7508f63f142ba8e8f1ec22c947858d5514f60a8c00589451ad635cc6778db70db22c9c6df8a5319c2032424d8c1d17be0c14372815d10f10c761638570853f1b0c46b416199ee0a7a0aeccbb0a0a37a2037cb25165e04c47858f991aaa29ec151800b128a35ac6b98cef1b6e1b6426f88a711c633744aa840d09623f1403782c71cf2275425e84c31d96114402b80550bb23dd45938a530a9611ec39286df1bd23384064849b19623bd477b8aa307320f7439e40dd80a607f45628b25165e04c457b8be915e62bb406e88a7063a2d2206ec8ef00a607f45628b25165e04c457b8be915e62bb45a48a9f152a10a4424815d11de253441a88c7164a04c453089f9140232040b1884911de270406e8a4914560ddc09285b70b7a2e340b0822282bb1cfc40684fd08aa115c5158511161e15c40ae85f1138e0cfc2db8376863b2cbc26f840d13aa20d42588a61140227e40b188ef063a126427e845509fe203c5878571118e26942f8858b138e11d419f828b0ffe179404b88a3111d05862f5822e81bb058c07f88ef106a13f422a845709fe13d458789a50be22c6c4768483067e11d449e828b01ba1ffc30c8789156503b6363871680a718846aa8b251ad625145978131158a07f445d849b124a118c7e28a7b054635cc6778db71b6637342bc89a3106a3d8457b8f0b1f322fa45798aed00161b640b084611d1e15d41d9821d06360c6473c87210dbe272c37289cf1692) (ReplayFast.packedGroup 6 0x10ca27cc6c7122d081e1438206894b268c5688a5b0fda1772203c54918210ea659285c114e20d62159ca6d05650bae4dd86f085cf2cc422683b085c302a405280ff0c510b4e2f9866a856727141d4429f964a135c4f8429d9656176c2f6427d884e0bba13ac5350a75070e2a184f8830b2cc45218b5c81a7071c14489f280df343c598406990ce1f6a01ac5ab0fce19b2001c45709fe115427e880f00060a7438d400380d2000c432806908ae11544078ac509fe13f4587858b051600d4034845708aa203c2208835158a13f4587871d12420fec4e389d5044201bc4aa80d30f9e00f44d885c301d228044fd8a61051d01be27e895500dd03a65058a0506ed034e41a818480df01a422b8455088220d456284fd161e1c74490818513aa11045628835089a01a422b8455101e13f4587871d124203741f7822107f6271c2c585830822034c46384ff0c9e1f3c01e838d13622adc2e18af315da03a45768af312ba06a419f8475058601bc3ff87af0d0903a60e1838104ea03a43e382d312c909d66728681140227ec0738a6104fa088a0e1cac5156e2bb45798835164a01bc25282990f5e1e94530872908c630920c2ca5f05d60062069c0d30462126422b8455101e13fc27e803481a708c403c849880d3115c22a880f09fe13f4034823109320a72034caa908ae1154407844109fe290c56c864f00d2088438d87cf007a26c40c2845708aa203c034871b11ea034c1c14185830a23ec47e8441106a2b1427a84ff13aa29842bf86a501fe2aca0c2c2950309062e09081170d0506164ea816f0962061427a80a1015202cc36b839b04fa178c24c418583062c92034c4fd09fe115c22a829e8007000c22b8455101e13fc27e864f080e1c74641828b006b179404a8b268007115c22a880f09fe13f4001845708aa0884118880f088220d456284f509fe13f44ea88fd11ea290c47188fb070612341e4871d0822271c21387cf1362193c2e1834d006a22144fc86a504fa0acc25e877d164d00d656c8b1b04fa12c405988a6800709d422b845504421c7440788350bbe1c742208835158a24842c1845708aa203c27f89d505d606140e18b2500821c7441a892114aa00d40018a5f12a5000e38e8835051a09fc0c58d4b008220d40b681b900ba03fc03489f9171e0ca444384b1147a0024044892105c208bc17381c100050616220871d106a2b14490845708aa0884118880f13aa1f3c4d881c3164a1c742208835158a24844ea85831a962ca40208c830516115427a84ff030a0e6c2fb894d0445177e5fd85df0bd229843e7803d136212c445384ff08aa110438e8c83051620d4562892113aa13d40c28adf0691229e4728b2484eb101c5948a55051209d2203c3fd0c72101a175ca5f0b5228420e1c7cf0442203c4d885c30e3a20d418a83cb064222141a6418584320a3c321806b00c62e3c0c284b10e8a0024044800305c20bac0e1440787fa101c57b8d3489cf088c2dd880885970b2c6be82a314f635545be8d7e88372cb4292841a848f1dcc123432181be139a16cc2d9165907760ee8b228287050c190451b965a268c28d4795839a1e523a5c74b165d227e0568ca48a17142c594489d90ca08741fd457f898215fa413c313165d1c863f38c1e8d27274444f464b8e422caa25fc4bf165d10ae310842a86db0db4598463791aa2ca230dc7010c3518364f18b288b9f311459644cb89962cba2e2cc4916590f8622981e114d50d6e59885d717fe172a19ec5c51651079e1f08b3081671bfc19e407386b6079c059807284bf298c12f458f959a2cb2263c44515fd0c5618a88a687eb236c59443ef91f623821edc8f119550dae0518a1484f3259c32542398b1e19ba0ddc5cf1661009600f801b037500860128021037501d603a8b2e841f0aac11f42098d26353a072c66705322c7203ac0e5164a0fe418c831b04f22cac18d831901ca0fbc1fa83f904722cc439a8543100212ac251849909d202542f2807505161274107820906d6299203ac0950bca0a2c598854309d21384592849d04122cb43b7836b098e23ac03a42799652076c41342399656087411c40e5843a2cac44e80e504732bdc4dd863916c62cb20aac60d1659039611c8b2f06260c6c18c83f9043a076c4138a710b8226ec1ed884504f20aac072815516f503964dd80e506b218dc089427983b609e244ecb2f063608e4595831307de0fd410e8b31150a150c24c8095137606a465a83da84732cbc595831b06320fbc1fa83f9043a2ca444e8b310e6a150c40084ab0946126427480950bca1384145849d041e0824596876f06d629944c8883511d61c8411c860a913b273c595821d113a243462b489d96522bdc5d7890f113a15b25d7cb29043a2bdc5958997086d2276595821d113a0e322e4c77b0b9217cc339866a975b1fcc2494a31965e10345bb84b688cf28f42338a3096e71af45c74b65939e2b1c40c4b599a4a2caa5abc8df08512d5655f8bd6962f2ebc59845cd8b9a2cc255dc21d119d2ac634781110d111b464328b2a8bdf02f42f744e589a61392328c6d10d7a1942551c44105b92a462cb82dc94a31a741ee4a4b910a0d244418b58825309340ce812889cb250c4a38688832b16ec31a84e4809f013c0ca4a47933e08ba2edcbbf0bb5290659381cd054900ae0cc802b032117162e28be50ad1)) (q (ReplayFast.packedGroup 6 0x181c1bf8889081a0e540ab84d5013d03ae595802901ea13842728b25109228f4138826f04da18ec13480eb180a2afc55c8ae10a2228b4539864f021e10240cc87bd0f720642075cb2f109203d4138826f166214242818b2d017e20841f98341149208d40758a330d8e174a272c849147a1b5453885d9074e14220a7c14f02160d1407a802904e202f44e0838f0c0e2cac40185c1165e0dfc44488cf072a2edc27187010dfe26e21bfcb2f043a1c6c5dc823504461c641bf8628868b03d4138826f164a22245978263817a1c6c53580f0821703d4137834502162c941f9888882172cc42a080f504de09b405f824902162704131823e829f09c401480f509ca28f405880ad15c2273c50d8511029e1a9450c45d98daa1ab22e9cb890ec9139607a826f08c70cac59842499a522cc2120c1070f21084e3698d408423317459240f5965e03d416841ed844611ac2f140f5965e07b44ea827104de09b431d8b3108c61f143df8aed15e62db407a419197521b4c0a789fd02b62cac5dd882b05161f1c30f822281eb2cc457089c108122154109821114722ae407a89eb0bb2043c0c88681164e025c49882410491118e5608b2c88132b844e088490566215423180f5145a299c087869503222182101cd0d076e1db410189a683db2cbc0f6835b96620b4622a8457166d07b616887bf0f922cbc5b68b2513aa18ec5708aed15e602fc05e849906b6102436a81ed03ce19e2204cb25165e2db44ea8aae83db2b841bf85bb10c22f3c272847d035630ac0f6435b85a21efc3e483a885a32cbc5b68b2513aa18ec31e80a1014a1b5c05f80bd09322cc44018ae101661dfc59986bd06b6174c26989e905a2102231ecb2b165e2db459289d5005218ec05f80bd09322cc44018ae10e422c94401891b16622b84483890906fe1f542dd8861067618f43478c1519a51c860dd85d30f8619e62e0863d964a246c570886106761a3c3a28ae9108208bc62e875514de2d520c8c5c314e61ce40c8461394022f6c4fe44e5908213922bec57d08b219e2215cba910322caa168c94712861a1a07ac9c108c61442046ceb10c7901264a282d0805300a45978443088a2cda014c029165500ce59285c1189500a64b1827104de00a43e487bf165e2c3407a803314e20122019c5e7021e01bc019408b8696088c422861310fe28d2037cb43164900a64b183f304de01bc137827112c600a45978b0d01ea1fd42158049964a00ce3958b268053258c01480f3108500a6138854d04de258c014826902e6210c10e823500662ee45218b2c8067316c592817b096900a601480bb0fc609c431d8269165a17fc4274029817602f44b1802904e209bc31d82690fea2cb442d803301ea1fea019c21700660a2c045884f011a1f9c0248b2f161a153454780430e41216e270851d0b99213e5de8c650a9a275a421c0bd0ff71c6c59747f5817a258c014827104de1ee43e18b2f164e0c645868adb193e2c940878a7116851f6e2fc866a8f8f2424427404f964a068402746338be618ca23ac0e516550e966328bbd02d90b5e16b8bc882032bdc47a89930da210da077c0ef020105a65398a3081d70e9411988f10c0e1f1c0d48b2501d602940538b8d106a28f43f789d5089a115424c88df0fb6110422b816915a2247c48c895d12b206a459289c10fea299c23a82090ffe319c09747f5909227041bb8bf50b86053c42d820911411fbe59387e1839a0caa3edc84915c629b451943a5964e08cc38d84570fba0caa0b4c9d5089a1bc45c78a73029e2fd2075c8f10f8e257c1a4884913820cfc2db88bf14ce29b44ae80a5014e2e3430388f106a620d41d280eb164e150c3f584830d0626b40b4852e874b181c47883a48f8f0d4c59383a109c220d444847af9ad62c9466685af18a5129e4018639094d05960af81650f2d1e8611186c70c351e6e2d385ad045e32143fb458797da161a071c1130d0a038c117477b91ea2ab229fcaad1659145e2a48a688803271c4dd84008503145c1408506878f14fc1e346618c7226ec08945a3850e1ca208acb2f022a2caa1dac1c70e85045652f89cf158e1b3441a8a03022a259c47d85ff0a0e00642d185a914861dec3a283b502462c943cb82990fc20fd66478b26822b2cac13081150df6097e6a68b26822b098452183b5164a045412f8b271652054c153874e84c3047c595425f822a2cac47a811f1652052405d8383063224545b741159656297c4e78ac70d9a20d450181150e8a16a44d18018823f21343fa85ff17a2198208ac115139e1b343f08ac70eee17f43cb879b0f42087459587af14be20d412f8add14060dec51b852f04c104564e786cd0fc22b1c3bb85fd0f2e047c3e388fb11fa1be447a83570d9a1f8456387770bfa1e5c08f8115164e15c44e386830b822c9428283f515261eba3e3cc5916551ebe1ab86cd0fc22b1c3bb85fd0f2e1e6c08f87a102462a9c5958a5f106a097c62c8a030f5e1b3452f837306c91ebe2758af306f628dc1db852f04c2180410e8c3c8e9b2c942da874d06751426598854b0a12077c59347a5964a06645a8819a83cb079428646f194022ea43f746a59752193e53984b48c53210c3b145e5975211ba2f1cb050d25177e59888fb0ff517761438cf88bb7133c26e8b3a8a7723441a644ff862633a227ec2210b2e316a219cb2f0626) (ReplayFast.packedGroup 6 0x35cc6778db719c2032424d8db3188e02ec6668c7317be16bc6df857d167e2db47ba80bd017e12647e2800b0db20c14014847b013e3d847cc804f1d1e3a6c370882e8057121c01587b11656014c596402b80be09c4015821d115622a444b8abb1d4a3a3c6b582cb00162c944a28d5514f635cc6778db70db23384064849b1b66311c05d8ccd18e62f7c18286e502023c2c2d7805f107e00a424389cf08f6027c7b0826f1f32108c5958f751b7e15f443c8fc50a860d4c28684e1165a268c41a8877081102ae055830c805700ac0808f0b1ad60b2c0058b25128a355453d8d7319de36dc36c8ce10192126c6d98c47017633346398bdf060a00a424389cf08f6027c138826f10422cac73c857514ee1b8c0cd82411619066e5958f990b5e33844a28d551ec2108c4678f751b7e15f443c8fc50a860d4c28684e1165a268c41a832111d900ae0808f0b1ad60b2c0058b25128a355453d8d7319de36dc36c8ce10192126c6d98c47017633346398bdf060a16bc05e80bf00be2fcc41f8029090e273c23d884b013e3b847b0827104de18ec134802b07da1094213841f1d1e3e6425784230766233c5958e7909863dd42ba881314ee095c6df86e31d3615f443c8eb103363a0c7e286e91dea3a5c54686eb19ce1bd466d87051dda0b6c2ae85551b52098c40c402b890e0d5c0808f0b1ad60b2c0058b25128a355453d8d7319de36dc36c8ce10192126c6d98c47017633346398bdf060a16bc05e80bf00be2fcc41f8029139e212c04f827104de09b41348c2f099e2c942a4810d053e135c5e1802b097d133e6df857d033720847478b2b1cf215d453b86e31d363ac43748e831d2e339c66d8b2b1f320d5c4058fc515322a3459689a3033620d438d892508ce12bc467807d0f362c6a25fc19d010104062438101165902365958e7914ee0232245c7ff0d0d121e5988b2f00c617bc40843458bfe19b2031c3531661017e31d826d04de018c1a2805e878f00142408b2d158a0ca464080ff17522f1c532435b8fda2bb44d4434590061e8c4ea838f012e0d14243848b047d0d162e081130e8a29c41a28a2e80bf2cbc031805f06b50dfe22a8b36861b02b4643405f99c2032435d82a30cde36dc05d87af1b66311c66680231aaa35ac592894518e62f7c2d78dbf164e15f459f800b0db20c1459780bf00c602f424c8fc516da3dd47cc802908f6027c7708f610c76013c7478e9b0dc2017c1fc8f0b0e1d017e59689d51f323dd45938dbf00be29cc595837f0b7a0dda02fcb251f3212fc595837f1752064202cc05f00b21d0a0c8c8350a41013e59780bf017a12647e28b6d1eea2c947cc802908f6275404f8ee11ec209c413684df0626013c0c884bf191a2cac73c8b2d1d960fbc18683c71e15102631d84d909a61e9c53f8869156208ba1bfc0c90d760a8c3378db70f5e36cc6238c1d17be39e453b800b0db20c1459585750dc616bc7e28ccd1ad62c9423d8f6107de0e344978f0b10f20dfc0f9c7e703e501266b58b251aaa01221e3caf7158a23d441a8c6d162d02367b08e8f0aea3a6c372808c874f275453984851465083e408820e86ff35544a2857c8417082c34c893c841f1a143448097041d0d1659381130d021d14293854b15d10c3e2f58a1084270f1c59840638426018c5928a71165617041bb4213965e09c4189840d09aa2cbc138846f1752093c189840d068a273c0318b2504de09b431d88030f460c3c4e7809f0c7608d43bf86ff04261b5c39e8b37074e152c5678a3b06fd0c3e2048701032a16ec5938b4f0a4e044c18744098052018c592863b10061e8c595837504de0bd2187c54b18250b064e78831058230e407f8bba85eb273c5968d43106a3204521887717b1027604f8425017602fc0148b37058e0c3c17a8405185e027403e808305be26fc20d437f812e337a1a2c27106262922176ca85164d093e59887ee84731d1449e8d1680c72084031419b84822c9a0ccc54b0a86175a0c8c103033a1e9207ac743049e2c9a031c0bb04de2c9c2318b2f01ea29cc59583770b8617042db840906ea09c42578ccd11761aec15185af19c20b8c11c8db714a6002c36c8e790dbe3a3c59585750dca36fc3d78c1d17be29dc74d8eb10dd235ac59784d70052273c26784dd14e62c9c7cc809f1dc218ec031810f02f60e9c51589e11afa28f43a284d303220ebc6d48d5508b235442aa8e830d2e3f1454c88ec80c72c9c05f809f04e209bc13687430336018c1bf8b37058e130c0d08345046e1c9c5e482ed00fa06643be4345939e1d14519877d0902152c20f82ed00610b365b282638d1e06420ccc41f185d03d65938b2f005209c4137840d096a0fcc5868a850e5603fc5d48b2b139e0dcc596409f813e03d4138834504c62b840cc8a49029e0b343dc87bf115e2cb20ccc0f503322cbc204cb2704e209bc586837f8e5603c21b4c5b70a75098e07a8199165e2c9c138826f1112098a0ccc199068b2cc459380f504de0caa0cccb2b164a027c1a2809f01ea09c431d8198868b2c9440189cf15c20b340d5c841185606ac15f4199965e200c48d810b18ee27042e080c1107a0ddc1b4821d0729017e02f806302e506463f187da829f273c681410b965e1354189840c813f027c59340eb964a1b545a7409f829e03ac07a827102160d1459580bd165e27042e08803071e))))) (q (q (q (ReplayFast.packedGroup 6 0x303c1c9839d0a262e2c0988b9b163605c227ec7cf09f9161e1f782228aa315444bb435d91ea0d722bec5c904450ede59487d50c19082e10583b68ac72b5464d45578c722bdc175453f8ba22f542e3453d898204c425a453b958e273c5b2822f17da2b7a296c5bb1006218227dc9d10e2e069c4a644cd90ca2252250c8771841125e119871a89271c0c25a442f966210b61a984e8879b005c00780131662126412b43c7889a14321e0cce70a5a2c4c34643bd8dfe1f621d7c615104608ba1cec6fb15b2088a1ccc9a30c950e5e3528a00870b20c42b1897116590db6597813102b90cc651e8b7285eb04c437342d1958a231a166c02d11cd0b064e389bb080909c622b8c6e84df0a5425d426d8b2e215a0edc1db079a0882134c7a30b82044c3a28417029e1b544cc42538d861dc2127c253164d092e77a896d1ded08ee32d8506840b14741b64201899a0e620e0c331065d06666418b2a82b321b45dc40f5827609da059cb251ad216641de409f94a633c2044c497167612d40448170813b01740b68ac91849026e4af895680db23ac596405991662c92016c02d049e2c9c31d8029017600b4595827108de2ea41ba805904de01b43d687010dfe21a417a406d8052273c0158b2f062600b4595837500b209c4524846f175201b41378b2d1a8620d443b809b100608d4637810f169e11cc2da82f481370274368897d18a2124a036c02d104101660168821164901564cf82cc808f2cac5968c631a8620d4479853d00bd01164e1857a805b00b45988b2f05a1010e6a28d0d10d100c62a58a8a805b2cac01689bb005500b6597826904de00a44ea806d01760114138863b093e0dd4016802b00da00c402184df164a1f543e186730c3a2cb2018c06d09be2c94401802b04d209bc014853b14e609c41368031164e275406180af01820f1c3a1810f149900c633b8046805b00c40238a3b0059011e05d806d06ea127c134826f0052275402282710c7600c4134826f005200ac03680bb008a09c424f837509be2c94021863b005a28f4023802b01760dd431d85ad0cca0152023c16d01fe02cc02380558fda1f7c64840478cca21a433585a1073a08ba018c99f059a272c5f68046805b09a41378029013e00ac4e389d500da02ec022827104da127c02c8b9906ea02f405f8499099a136c593863b01ea16b433286690f621ea4145802d02e60152016c02d02b2087c5dd8217090217340cc82f106ae00c4202809b0ef903d64ea816d00ab03fc5c78950808f2b1c3f189fb0cca03fc621404594e62cbc52f85ab09be2c941ba88030de60ebc1c2859309a60a2c1604043964e01b453989d5005209c4137826904da000459784df099a127c5928b2b01762cdc02a804506ea200c3a180430de60ebc2c983c709a5010e05d826f04da1d0c05f8b2b164a09c4134863b00b229940b68173008616b40358047038206fc07a8173085e2b9c59641118fbe1fb459e406d965609c40368a61165e0c4c258406d8aae0444178806d13aa00a4137802b04da18ec5968ac519020dcc41a80ff1402231c59b80bb0aba12943d487df0fce2cbc02a89d508ae13ac5938743040210b4240824b04a208ec24b84a0822314fc27d854b13aa00ac4e3809f164e2d6c102853f072e15f405d854b13aa14ec01589c704e218ec1e087bf0f622cbc18984051846259c08843c18a7e13ec2a589d50b0e2cb2102c3c106ae25440f3411195da081445c88b5116e22b45198a3d08fa1a2c3338111097d161e01588b90c7613ac23f877f0f86290c034c069165515f60158af712fa25e44bf84368a7f155c2c387a90afa0d5c1a9853e8afb161c41387a70056271c04f82710c760ee404b8b2d0afa22e43458655163612c22c3cb2d0b0e209c1388c228b0f00a456280bb13aa18ec640855d165515f64d18b2a8abb268c41a876d10d221dc11745578056275401482710c761ec41028aed165e02ec18984b117522cb4595837510d22b1441a86228a7714ec138810a8a772db4597445388a627da293c6e10dc62c4c74d408d9d960232284c9bb108a21bc45e4503938e26ec1a983ec89cb22ec2ab44cf9a122caa25fcb2b069232cc4a744ad94ee1b9474d83cf15f5126e596826518c5121e4188a3b0c2506960d2874688132ed465d41f18c9623442d3858683d707ac0f8816c87db1c6c2b8407d81922e0a03bc07700fa0f0a1e2c1f103d61ca21decd7319dd029605080a501521dfc328432b93aa1134574432387860ef44e387cc861b27544e78a8485b721941e2429f948a2caa12bcb310e660caa11fcb2d11d610c20f9cdcb1bc10626747857518a900ae597802b16620624168419b9afa35fc3ad876116790626015826f010b118c593405f8f06351a015c02b04e2017c5978b6d071e025c05e80bf013e09bc1368b27064612b42a48b0d14d212bc2068427083e0214261877c80bf0624015863b00be17044018bf30f46044c58086d5107e13620c4c029139e2cbc0158803017a02fc02f884b013e09c4137826d0a9628845058a1d071e170404b823f165a2b140f982571752233c2588499031211cc3e187c90e021bfc0cd425794022d2a0f9c3f307da0ee20cdca43155904064ea84ae80572c9c0148487139e00ac31d80bb03e62cb2027cb6d021500ae59781011e16121c0158d6b05962c944a28d5514f6) (q (ReplayFast.packedGroup 6 0x18262c08ee11dd10b4e3f182d28beb2cbc26f8a30868b1f8c1a245cb92ce0ffa2cdcb290eee18322c2ce850ac90e5e2d583968a672cac1f78b2c878f14cc28983c6897316bc2ad448189ae2f0a201c6c713150f6631084d88777268c64143a5898229921bccce10b5e1a32178cee116e90b363e985450bdd08a63108131164a200c40240b38a1202cc6aa42259ad2188a0ddcd2b0c2a151206ac1ef0d2e00b41898b2d149e008c4e7813b098203f45d183a5038e303c143827f02da299431085ad01aa0d441aa81bb0452276c06784fd044a1612114c22903de1a5c0168313165a293c6078023139e06ec0f38ae10a9613040e3813b050e09fc07e8a6517822c945d18425044e120417883bb16560f6430484310bea20a411587a08453161414586630f621ea42e541bb958a07ba06ac5ad050e00b45d181ef149e273c212859b059a0fec06a8ac5038e100c0dd87a906f20a2c2c28c3b05e208a21d2c3130d2e00b45968ba303de293c01189cf027613042128777159620e425c84c1004604ec0f78697005a2cb41898a4f16561f8c2ff80fd06a60d54584826d0f960a1c4ed83a48973166c2e5800909711a5e09d8697050e09da34bc13b017e02f41364693965a23f45a342b988d60ae411143bf8a860d4c1df41ef9662150c0f7415382a60132276c4c109d91a3666a89df0a7912e622084b88d132cbc38d84288d0f2cbc38d89628cf32cc40e6843a8bdb22c445285ec8b5b16b459545098a1233bc6348b7f09c919de2708ac709d119ce4188c328c971164325466f99c216bc2ac4669860e1c32333c9af131e2632332ccd11289196e0968d5a87af297c47c43d18e4e0f441eb8b8a8cab2c943808b4e866f273c1738b2e866b00b413f432f865e0cdc240432f865e0cd2305c56314a5048e59487011951046e08d81230c15194641a89910bd913364da84cc8c9736f46684485919e1214611463d8d8e1d8a20ccb3b0efa106231dcb271b7e11646e388c887c303c41f040ed81da088a319ca59165900de01b843a806718e401946298736126a064c0c919de31a45bf8d2e8c4706bc6b98c6901663554697461d965a186e41a8ad50fae318a04fc6cf013d185e2b08563013d0ebe1d78b24861f23f418742e3835e0b8a30aceb318d518067598cda8bdf3acc37445e39d62336a293cb3f0a4d177e59f8e9c8bb329dc29345d19bbe2f7a165c2cb1b6915ee1658db680170b2c00542a3854636d22b1c2a31b6d1586151800a86070c0c2b0455b860615ea29ec3031b65142645d855a877b22ec35d40c98192156a06ec0b101b9076e3b983bc826b04d40ed426d84da2cba170c0a90a11028605082e089f302a427c44e7971a139a1c0c3811651148e2b18b2c899f14f4597420184022cba1ccc399165509c609b827088fb185c59742f585ea2cba23acad30fc910ee5b58b30886f029c2ef43f18ef62cc21cec9a516610db621d879486630aac04b868a814b2764052424183920902104c8670c35080e31981ec83ff21944c88265086d060643588ff0d25058e43289f4828735ac16582ad028637a45ee8cf102c6060204fc6d9013d03d614680f4813f027c5ee41af81921aea0c0cdb71b66311a0a1c00b1b6e1b6209ec2cb1b52002c6da86d880d32e7428b40438086290c0c0806915322a9455088f517fa23f447d8357165e04f40d7813103fe2cac00184af0fba050c59341ff965e0c44597836d02620acc3108b2b0d8e268c25285a107e220d41cc84cf01ba08ba0d7cb250e02187c595414384820e72021cb2716560d5c47d88fd11ea2ff45528069030208d4550862104562a641ce8b2f181e073409882b3066220d44d184a5118e010c27a844d02861a3c2fd83f104122ea42c88a010406324423e404393462cbc6078835039a04c415985430c420e4c021815d08de06c439f864f035e192c38d84d3045e02542fd824503fe11d223ec8cd0c01050e0c082b30c422a645528aa117fa050c0578329024a286a0a1c331069212944d184d30b3e08bc42e88690516244c3ef8143171e324468843f1906a231c4d185fb0eda2b9c10485ad0b22235c4d985d08087268c5d484711636320423e80430b4e23344d983f1045d0e765978c0f02620acc24e8b4b0e3616641f68b2b118e12bc4678393083e109c261847117ee144c51c839d0112001c297422b964a1bfc11543818dfe15ba134cc0f1ec108ae5928803075106065978b2904d208d40c08b0d17d506065948269070208ac0968069154a12bc594812d0afe2cac07f89a3163616b414381d505e605d40c08824845708d4115438184d22a945978beb165204ec11a80bd017e2c3424c8381164e0ea40ef82ab05e50e06093857f095d09a65938a4315322a945fe88fb165e09a42268b290276077c09e84af096a0c642488b7884d3353429185d914e209a410e8b2b134616845738c0f0bc509a629185d914e22ca409d85ef08aa115c6998b37070209a22f7c13d165204ec25745e3965620d4601846706911766594813b1ab62c9209ecba916560642034cb2b0bb201a410e885080d32a9447e88fb00d21be409e8709165e15fc13584ae80d3290c47d85bd0a4601a22eccb2f15b20c4229ac53519d9174e6388b2a8ba3233435186008b931c0c42b45ab94e629c429e8b248b33000c595459383ae2ad21cec00306a6) (ReplayFast.packedGroup 6 0x2cb41308133165a2b2c59589a3028620d4349414382662cb456585ff0c42050c3bb87e3165e18ac632863301520edc029860f0c22052c09382ab0afe0ccc1e28c4c830f04c41f08688828704cc59581870c42094c0a1830b1659094e3108133030e2cac3bb872d04a62cb2185c26301860d2431087e30bfe268c4268ae501b60154029887b14e22e92129c621158e273c3bb89a3106a1294356859f05a210f20c3cb2b030e047c5964187964e2cac09982531e162cbc6aa89450262226c185818716590c2e59585751bd20ef428486171cf2182c67885d91d1e30643e98f991b7e2c9c3bb8ee1114635ac27281ff1d06180474b8ce70ca22d1418f8777114635ac2d78ccd1bd233842af8c0f0ba63f1418541878262130426586210eee1f8c2ff805307de31941db86430466061c56d831b081d050e597813109be0c4c1ba814282672cbc17382531bd204ca30ccad519021d143b341338c422cac099884d165904ce5938b2b026611ec59787e302623d846668ce10d4a27b41de86170c1633c473c85d904c63dd43108fc71e1635544a282f703fe18647e38f0b06263e6443c46199f3221e459684df06ea17d456a8c2310d2275440c4133965e2cc41a9813284a72cac31787e3132e2cb430c85ff01b6094c59685bf04b720d412d45bf965e19e45934253965a17fc4cb82530a4604843a24253965a318c2ff82530b7d098e31082628ca33b84328467f884a0c54608467d88f205c2328c71309de3bb2300cee10dde3bb42a2cecb037513be2f185450c01092e277824b0ca119d667a86a919e5024e59589a30126036a12accf704aa2b0a338c349186208ba328cd310eb9188e74782bc8c370d4c1ab8b0887a7223c60341c383860f4c1e8424f9baa093c6e945e1965e15ce26b8439099d15962068c23081e275424345298ca22caa256c719094110ae73c8b590aca1802178c2f1163d03664ca84748197036406585e0872f30dc2e94385968a3f1c449434b83762312084c1090e7d0afe56f8745069220641cb8abb1749035e2a185c306a6035c2ab850115550ae64c8823e848f2b5441a8877132223ac42f88811355035e18d812e81270e644148626811b0d041b6402b8c4200ac593405b8e8a094a01ac265057100ae5968b2b011a1f8c0158b2b165a2cbc2e183b5079a00d43f0849d095900d65958b2d165e268c06b8c0f076a186c32287e302622b5441a83530a8617fc632859f15ca1db43a287e113aa2b7c46387690856292c2698a5b10f6190c002883f057e25bc1c286950e4e29b4049805a80572cc43bb83ef0b7a2f142e0803500a618440158bc0806b1ddc5958b2d134617fc04680350ce214a41a58246895b126438d812e876b2b5441a89a30bfe010c241425393a6094a1d3cb850c450d9e40d8c2310310d861e08ed4818702b406142498eee2cc2123cb2715961ddc2ff87e304461be435f836107162af4199810f076907fe6df8247164d046e305861719e212b2084c3a7096103b666a863a811b170c15587370236073c3bb8b27165e02340848367029a2cc42268248811b2cbc08d8ce10e6e35ac0d78d7313da1ee46f486170c1633c43bb8fc716622c9c3da87b70eea1dcc0e78b2b165a268c2a1835308c6310427489d509c220d425288070ffe19d42de8f99118e167c0ff80ed0ae6153c7858ee10119198e1898aa2868b298426084fb068917d618985f48c2b339c3004345906a24e215ecbe70c2906ee74181ba848f3354331422999aa2e1208dc11b1659050e6118054823719d45e987e30bfe08a4123873705562c9c59785c302620d9c23d8f75128a33840d78d6b1ae627b430581430f7e37a467886171ec236fc7cc811b1e161f8c29d8d55165634bc0298cd516623f1c6e3854f1cf23a3c2ec8c190c4620bc30d414397a619d40a18b2d0fc617fc114c66b1655050e6df894519c21cdc6b581af1ae627b408d88070ffe2f4c33a8b27048e0aac59785c304520d9c31b8d551a5e33546e38f750c16050c59641bb8bbe06ea0a1cb2f0c6e2cac1a280c70a0a17fc4d187e3113e12946f482bd028633c429389a3165e2d2c2ff847b1ec23e64785861b18c6148c1ab89550cfa3f1c43c467d939e290c16882530b221d1231bcb2d0a771914595434593460d12123cb2b0cea2f4c1238b2c857b37a43114247965e1f8c2ff89a3006a19ac1a285ad098228a2102c71b081d07ae47e8b0882372cac4328b2b0c5e2cb44c985ff0556046c3dd8af7165e2cc409886750cfe19f41a28035164e0af406385ad0a86081441a88530eca2b5447982651a8e091c5d481ea840b2cc4317899300c62cbc099c4410409046e59685ff165614ec099862f1326035c3f186750cfe167c5938b63179601d459882650ffa18dc0a581270b42094c56a88350e8a1e5c08d45a1965e11044b0453b8fc6168429d406386ae263457b806281af035c06583448cdb1b2c5c74133826604b431b453b932e18bc33a866c816302b405880c3818614ea370cdeb005a37a2102c20516611b4e11087cf13b500de01b8b308d7b200c54046b190061ac46aa85088d1b35a459282250ab21a3235dc22506f11ab62758043156d0de66b48b2519c233342d7855906f11a9666685af05c51a8e5938dbf08b233fa34cc7850f0e1b1230ac9ef0c291a5e22c892c8cc7371c311c45917c1))) (q (q (ReplayFast.packedGroup 6 0xdee15f8f8f1a720bf635982b885cb0bf478082e4860f0c1c383436d860e3e021a2caf90e0d0cce57c8f80865f3bbc78243179dda1bba185ceed1e090c0e2b086da85c71b3c36d42e18ac21b62005c00b0db10b4e36786d8857f3f1435a42bb9f8a1ae215ccfc50d6d0ac67e386b4854f3f1c35b408981122cba149caf107a5029e053863c84fb2d5c59741158a8e04520f8c1f1165509c615c8b2c84c30eec59641c183820cba0edc80303b5096e05382e084ab029c27c42478a7e2ca20a9c31702a5083632d8b288417281c597418582420c0a0aec1d704e1028e05184368243142429e402b80562cba06cc2e319dd031e43b89aa80732cac73c80d8805700dc59680c7006e00e4596812113aa00ac5a58ad50626137c0988b2b184627e436183db0a9e11ac12341218882031a015cb2d006e00ac063cb310eee2d22015c037165a0f6c01c8b2700562124098812113aa2b545a58adf1092270410e88bd069a2cac53688d1119a0d2419f85fd0c0a148c34189a10416031a090cb2b024220341a2823115550156468815c80732c9c5958b2d0bea20d401b83db15aa04c44e0884900aa23bc57089cf030a026c15f8369157600e202ac037109204c4598805500560484524831b06320d0439a41878e322d9a0c2c037109216ac015812193820dda02ac1e11aad00de597803700aa016e2828b2680ab01540c2862116562cb42ff87e30c56268c33583bb0a46036c521812100b50156596826116562cb407e862100aa2cbc5d585ff0fc600dc63285a2830b2cc45938543006e077c1538b2f0292015422a8457166e10bc106827e82bb1d14336834882872ea425a4139965a096a02ac143165e00dc0a48b27054e0154061c5f5165d01563a78b2b139e2b1c01b8b2f0c4204e40a482630186057455d848700aa134c43a82d30071057609c8b2b04c6030c4e78ac7006e2cbc0a48375165607c425f8bed057d050e01b8b3106a60bb2016c02d09fd04e601b8b27005300a45e0413391ea04e208dc19f05261fda08ac2b104f900de595811b0d9a00dc4e78ac702862c9c5968645022a0f5c507839d06a60db208dcb2d006e057459587e300a6046c1cd83ef1719046e5978133006e2c9c0a1815d09ae2cac5a58255139e2b1c029880307360e2c3808a43030a000c228839d141e0fbc37884970235061626b8b2b00a60e6c3808a430262273c25a8ba90c260fbc507811b073a08cc0c3415d965e04cc5a58255026200dc4e78ac7164e050c2a484d70eee1ab45078a23143e27ec30986c3175212d40ae8451089e12240c2867f046216f420389c706ee2caa12ac5e10287050c59641eb99fa2e320a1c01d165a00dc0f58b2b139e20d45638adf028629c41f789cf0eee1f8c2ff89a3076e183444f851f0e6229320a1cb2b006e050c3f1805283d72cbc59381330af204c44ed8c7e82872cb4310803716560ccc1f78835139e0c2c1688f611bd239e46aa8a7b0ac21ddc0a185630db20e443058cf10bb22b1c3568add15ae095423d8f0b165e04c44a28f750e5a14bc23a837b167a26cc7cc839f1f8a07ac43c82bb03fe35ac272439f906a00dc4e78133165e000c01580e9069a2aec309433384aa186c0998955165d0c2e3108b2f026600dc3bb8b2b04aa0e7c18583bf1f3215d46f48e791aaa29ec2b081430ac61b641c8860b19e217647478c190fa607ac7e283ef1e1625147ba8ee1057635ac19981ff1d0618040c48651168a0c7c3348b1f1dfe1c421dfc937191617c21cfcb2f02662c9c18983150e96110c63f43339aaa1392185c61b165e13040988b27006e04cc2a180430006112c26285a1099e15e440084dd0012203c287850d091a2e2c33e42bb8faa15ba12ac037048b2cac5968556831739e45958e8f0aea222a08dc7ab0faa014a01bcb2b006e16fc3228b2c81b33a0c0c44037965e0b9c01b40c790fa220c3094037806e2cb202fcaef01b100de01b8ad508f63d847ba8d5514f62cbc7e38b31026637a45958e79106a017c785854f06a63a3c2ba8b270a860f3401580c7043a15c47cc83b3084e338406482bb13aa115456f8b0f08223b2c0318ee102363bd412a839f0489031e1e68b310a86153c1a98b2b106a2b5406383cd0a61031e2b889c7069a0aec4ea845515be2c3c1a4871d0315018e5e68b3080bf00dc595883515aa2cbc0988991164e017c4dd8865018e018c06bc075164d018e03189d5118e2b7c06b830a80c72cac4c888650c7226ec03187f281af17f45778af5132218e44c28b4d0b22048408b848a818f2cac4c8805f10ca18e44dd8063006e2c9c41a8ad5165e04c4598813300ea0ccc4ea8adf0616031c539849f01ae04bc01e8c9281af2cbc22a88650a86264441a8ad509321ccc04a80d7139a0f4a063cb2f13aa1d045958991137618e4432898d11ee01d406c883515aa308c37885290c5a351c46680c70f390cce3a08991137618e4432898d11ee01d441a8ad5165e04c439f88cf14922c6c46c8d470ed6031c0c5c5fd0316148a185cb2b029629cc3b5405f965600dc41a8ad5165e04c426f830b043a21ac4368c2300bd0c2e5988b271656264401b8133084a2cbc26f8b2b106a2b540988315062617d40a5849904a7273404a83be82972cac41a8ad51846159446c881c82871ac41564037965e130459884410af21cfc18d80368267) (ReplayFast.packedGroup 6 0x1296596804304c10fd600e8d54842f3b2c76a849682432e4411740d98b5e33846668db101b21aea033cb2f04d60214594828716562cb402182610516249c5628b2f106a04ec033812107e9019e594828716562cb4021826105162b144d18835086223b4597826b17d6189409d82f307ea273c49382ab165e030c18985e508de2c94100840d140230e45fb84c309b61d142698217043e246c065833109e613dc0338cbd15e10fd603483f4892f3a0c2ef8f99165e12942c086010ca2125a090c9cf147a21dc4fd85e501fe332a024cd55024236a40c280488973246c25c44ef91823da448244dd936e215225ccb2507e9084653984df042112967cc8b2f0dda347c24bcb45063e0b9421d8f6089170b1433243e1964e11646df8da90ab629f41f0448989ba04521cbc39705e1119e1de85090c9a27fc6aa444990d2217414c828b124d10b614c821687c32c5467343d39dd22c54660423b9b522e1411d43bf85ea209a1cac2a305c103964d185fb0d1e03921c4c445193d0d2e592875f197d01166668044855f333467082ae867f1bac765834b073d0b16666866e84972c940fb824b05890c8e17f8d5905cb3dd41e94069806601a45988269964e2ca40ea846304d62cba019cb2b006606a4592403380d22cbc1738069164e2cb41348f611f322cac2ba83bd1b520a8c0598a5305c239e436f8e8f0dca36c431d8c190fa62cc42a18dbf1b8e00746aa883513462c947ba8a7108f60b9443287410066129c1a987d501f61fac5a342e59e160efc22c8da91a16338425c404599c216bc0224277965e2cc421d87dd0b4109a65988543039a1474216423b9192192c2e8419195da1292034cb2d00d22cac41a8ac513462c9410485330456088c34941898faa08f2099c71b041502ae1f787a080d32cbc5928133125619d42dc80af015a2ca409d8287199a0ef46d482a3016637ac04f8a5319e20edc76583cf165a3a3c6d88d69164e36fc22c8277170e371c6708625017a02fc1558be10d2215640558bcf17ce313c19886a3138e3b847858e8503123b543288ee91f3201a47ba847b165639e42e989a30b4e064458d81f104d606c2093cb2b106a268c5628ba90982148438c857f024e1b1c52184a082672cb4594813b050e2b145938277017a09a459589a3106a1a4c0998b9d16da2c3459b8687119e000429087190646088a099cecb077a36a415180b314a637ac6788db11b7e371c593845917c2188c5928b2d026600746aa8ce109de3a140c48ed50ba61a7c1978b2b106a39e47cc8ac5013e0edc1e78f7514e2273c23d81a91dc218046ac831f04762ca4099813b164a06a4770847b14e22cb44d185750b5e17045c382ab050e09dc05f80bd0c4a338422c8ac51d9637ac7478da91ad2333447a898907ee248c1f081f905c908ee785823b0322122454a84668647049c4fc4269964a2cb45938b29027617045c382ab158a2cac4d188350c3e1a4c11ecb2514e20d642c3423b88f63dd45a28ac51d9607dc3768b21063e34041838f8f047623bc5b8833f10922b844ab822e84773dd4770869d0d563dac4828567047a34e415c82690aa1064677086010891055e38c86ac82672cbc0998b29164e071c5968ac5164a2e7409d82b705e62c343128b6d055617041ca823b11de2dc44e08bcf0712138c0ab86070fa2233c2bf8b2b03221c6211dcb2d02662ca459381c7056e2e74586848b164a170459b82f305562db405f862502760a0c2a482c705f21cec1918837164e04ec1548ac5139e082c2428b2b097a130c64089a3197a157411d801889172ca45b6896282672cbc6668ecb09f23d842d7847b139e2c945388f75077a36a415180b314a637ac6788b2708b236c46df8dc717c2188c7478be71652071c04f83b7079e35a409d82b719c2122c05e80bf0ab2125c7708c37062e3a140c486511daa0bfc77481331e162d147cc839f06a6174c52883e082672cb4368813289f311ec4e78b2514e23dd47658ccd077a36a415180b314a637ac6788b2708b236c46df8dc717c2188c7478be71652071c04f83b7079e2cb46b48b2f1f3204ec15b8ce1091618942d78b2b1cf200e47708559092e15d41758e831daa3ba461b8c951e161944244cee1181e0c5c224c69d07ba114221fcb250daa10fa21bc33f0a350f863828d0107c23e3c224843686db3da41b68489057e34e458c82b885fb34e41b682fc8973333425c4437886e2302157c5af055d13be59384591b7e36a466684b9186d133e7b0839e892f33444ef855a86f73dac1b6847b060e0dea0c4c189165506165938409074e277c0c2448b8b822ca4143851118ba2c9c51d8277170e134c31282ab10c1122623d8344890f1a8c2e944758d1e19aa15bcb29050e0ada059c3bd016511465a2831f08970c1c680837a838715ec52941a39d96062a0d0ce8f1cf2306401c819f9d061804328839e833b06840ce81a3033e070a21ec2c3045d10de7c68f6112650f4e438847b07a50efe5f38e830c023a5c37a8ce70e0a19441df43fd8bc613bc2ba89e687a71c141e940d9928a03621c2c6eb118a1bd41c243d385623e3c1e98d3886870c64400834287c31c2c1bd43bf85622d141df8d3887a71acc15343c58a4a0ff21dfc99d054d0eee15c8d3886673da419943b79d1e1b9439185d885fb3e3c17e439f8dea2d141cec70510e2)) (q (ReplayFast.packedGroup 6 0x3554681855f13c2152c675810f0f15020e2a288c4808f267c5978b29142e052426f829906cd00c67b08f7508f60682017c42506260fec1ab8c62805b0d94595802f0c3a00bc0168b2b01060d4c01780df006e2c9401686cb008e2cac4ea8b2f089a28f436a8b8f0062105a041c0b1010900b65978311165600bc016861c80db098c523402d805e037c3f18047165600dc592806d073629c40168a950c4214cc0a787a10be6134c335402d805e037c01b802d008e0d4c59385431516118c04189d5164a29c45958b2d0fc6032c13185ff13462b9406d83d510f62062041c62101bd01b60178353164e2cbc1a38b2b018500b6595802f01be00dc5928353164e2cbc0238313084a188421980f715ee2a8454f8a95005a166c4018037164a1c040a0839b06ea1f8c131899f010601b411787450bca1cbc1958aeb107615f437b40f7805e037c01b8b25008e2cbc5958433073611ec7ba8313084a0dd477086210fc62cac5968c630c5626141b18f990dc239e41de80b30ac60b8430586df19e217646df8b2b1ec22cb4765849b0bfe0f3c78580db19c21aec0fb8dc7070a10240dd406d84c6267c03640df965600bc13480c281bb17e423a40c781be031a023c047165600bc06140cb91960d2426987da81872cb41da40479656011c017861c812718846834047808e10ec5974047965a00bc1348037164a0d4c595839b04121f8c2ff89a3008e218c3638c0d0c4e11b428580db10f6098c06e8618808f00bc1348037008e2c941a980f7005e1f8c2ff8037164a0e6c0498b2b106a268c53880c3019503de3f185ff0736024c56a8b2b106a268c53882090c42032c64e89d115bd03764ea82ec81971f8c595862104c62e9452584be81872b5456f80ab861a2c9a023c02f16562cb41da8047164e30fa023cb2b005e1874597831316562cb401780ab008e2c9c212835308c618846318b2b006e2c9441a8ad513aa2b7c3158c9d1346167c2ff81a710060cf413184d30a4605040a5897118f902ae5958b2d005e011c315861d006e2c94597802d0c51011e5968047005e2cac1da404781562ca442c8b2f008d02ae593854316520d4c2808b2f09fe0f341bf4047827600bc13585e5008d026e0598dbf1bd60de46e3840881070dd42a1899f0cee2062036cb65160229cc611406781ee04a2017c02f165e019c21980330262114c3448233089a108c18d83411656135c0a185e1043a2cb441a89a30a4234f403683b080ef057c0b3406d96562cb441a8043095901266f486e1178100be03b8b2b005e15d47478e79199a0ef46d4839505462cb400e8d550a12294c36f86e51b6218ec60c87d31b7e371c593845900ce00cc4a28f99165e0d4c23185430cf2012476589d50fd63d846f4818b17c200e476a84971e1626ec432807506d20bdc35185d30d3e0cbc0418865165e04c44d18835109209c403683ab12be24fc6a5810881073b84300832280ef00bc0338b2d1656155c78582b30322273c2ba8e8f1cf233341de8da9072a0a8c00e8d550a12294c36f86e51b6218ec60c87d31b7e371c5938459165e00cc0988945106a3e6423d8f7506a612246078f6105a20bdc3328d0b1d0600e41fe8083158a010c4e78b2b106a188442489c115c2026c03b80dd021e0d2438f86910b6e083a041cee10c02194437a8b450e0a21c47c788c1120a3da417885d30d4637a41438c01017a02fc24c839304823b2c28c8b0d1daa0ecc774844709dd01de4e78b2b134620d4570809b0592286c53985a707322c6c10e84b08093118c1e684551a6d00be5958b2d134620d40338621165e0c4c03b81310186137c00e866313aa308c25884c3005e0d4c2128b27022a150c0ce87eb1872157414c87f70b5a2c6a017ce79199a0ef46d4839505462cb40338b2f00ee00746aa850914a61b7c6d883130262137c61180c313aa198c4a2802f0b5e0d4c0418f0b09fe338417b86e1009208ec74185d90bbe0b343518b590856085a041c4df1656268c41a88eb136e2c9c2a187eb0b9e08fc3788877187225043a284d301961a0a03bc02f165e2cb42d78f991cf233341de8da9072a0a8c0598db114a61b7c765807708763d840418f0b09fe1b8467885d9079e2c9c6df84591b8e2f8474186010bbe1bd4670801d05ca35541f086511689020e1a98b2516562cb44d1883500ce056459385430fd608ac3a08265168e1e8203bcb25165a019c595822b09f627041c786070f4100be597831316562cb441a80670c42273c56284a5051600bc09880c309be198c27a86f1184628ec5fb842d0ab900be59584a505162cb402189a3106a2b1434989211d962cbc18985af1f32019c73c8ccd077a36a41ca82a3164a35a452986df02223b841a98425005e2cac0338b2d1346010c16d402f9e1613fc370801d19e235542ec84e5079e2c9c60785431ec201dc27a821919c200bc126804919d63a0c0dd8a790bbe2d643288ed5168a3ba42778ac3014a02aa03bc543003a10140218a310726002428c807705be0ba420e841b01060c941e141119006010c4d18835158a10c40c889cf0c422cbc57081ab12ba044422082d1123607a41d58c5d065629bc49d89350c81044602189a3106a2b14218895d12b22b844e78621165e28c40b48211086e112443482d102222bcc2ea44ef88f63dd44388f8f0dda2c8437a830709dd) (ReplayFast.packedGroup 6 0x2bcc4b781f50126295c5014029817a33340118d550a120ef43058da91b6218ec59384591b7e371c67085af0ab6342c73c8e830bbe158c17086df0bb20b343008f0b005e00b401480691cf22c9c22c8dbf199a008c6aa85091b5236c46e38ce10b5e156c6858e83077a182c31d85df0ac60b8436f85d9059a0bdc05e802f005a2cc4595837501363dd405f8b2d158a20d4018c693018500a601c80330ca23e645a2831f00523e6422c8f0b0ae63d840228de9186e174c06540299eea00c423d8029089637a41cb40cb85e20db2061c803041217041f78188817f11ec73c8e830bbe2c9c7858b2b0262251402486a318123e6444d8f61033d026e5958375084a01a40178b27017a00b45988b9d05f6026c037cb2b165a20d4562869309aa0c4c40182090e3228c421c844f080e04fc611820b003217b41b98877024e169c03781250f42290c0be825481370bec26a8b27173a15242128313165604c4244810d1846082c3508b2d0986101c41a8051065a234c0e0829d115a090a034c0bd199a008c6aa8509077a182c6d48db10c762c9c22c8dbf1b8e33842d7855b1a1639e474185df0ac60b8436f85d9059a18047708f0b005e00b45958b251ad625142aa8c090ca22d1418f80bf1cf22c9c22c8dbf199a008c6aa85091b5236c46e38ce10b5e156c6858e83017a0ef4305863b0bbe2cac59289451ad6155460486510ac60b8436f85d9059a18047858b45063e3b840168549021a0a940348b2708b236fc66685091b5236c46e38ce10b5e156c6858e83077a182c31d85df0ca2158c17086df0bb20b343008f0b168a0c7c244894502623b8418980490402082c1578ecb09860bc434e8cf7013501a674785d30aea0bc40348291008a37a205fcf7508f61c1405f847b164e11646df8ccd0a1236a46d88dc719c216bc2ad8d0b1d060ef4305863b0bbe19442b182e10dbe176416686011e162d1418f8f750e0a2c944a28d6b1dc20c4c0cb8049055e0bc46808f8f057634e415c8567120a3da47b58f6105ba117c0338c8d0d561d4a05fce8f0ba615d41788d011f1e0aec69c82b90ace24147b48f6b1ec20a440148de880cf040c0334045808a2f0205ec02f005a2cb4058cb3115c2273c56288ef03cd026e35580699f320dea027c4c7040901165b680cb009d00be017804500d1013e5b68422808b2ca41438b2f0276026c15b862504f60aac0168b31009e273c02284dd09722b843a280b1164a21245744045805e2ca4597813b056e013c23d8f75017a02fc1368f611f3237ac73c8ccd077a36a41ca8391054603646238cf10bb20a1c2d78ce101360fe41fb83eb0c4a09ec1558b2b132e00b477080b1164a35a416281851d06177c1668601164e36fc22c8045186e2d6432882ff073a35644328a7103e20b042e08113018635a4592890b0e921c92061c349045e20fc60d409b805e026c034c06901630834593409b96520a1c0168b2b01362cbc09d82b704f618941558b27041a2c9448d8b2d164a02f405f831302762cc457089cf134623bc562883503fa0eac136804f140206ac6118211045d026e017847b1e162ca46f58e79199a0ef46d4839507220a8c0168b2b165e04ec15b80d9017e02f46238ce119e216bc2ec8b2708b208345928d69058a061474185df059a3e64136804f1ec23dd40cf8c09186e36fc022404785e21142017c047164e01d40178b290a9a2cbc09d84cb095e111459b82b6808f2cac30e8b2b0aea00bc23d8f0b1bd62ca40168e79199a0ef40238a71164e33842d78b2f098204ec7cc84cb056e189405f80bd166e30d427e826d026a03cc10e81071d1e3dd46df8d6901661aec1278dc70386185c5f088c90dca3a0c01c8c19059a19443008451165a0bc408f80e50ba635540fc855e81072cb45218c62808f00bc5948b25025a2c9c13980bf017a2cbc2cb812b0d0d00be595802f005a2cc409c402f965618745958b271e163d846f5802d1cf20ef47cc80471eea11ec0178e8f0aea083405983790ac6311c17086df19e21b9460c87d30342030a017c02d008e11ec7ba8b2f165204ec59382831f323b840178f0b1ec237ac73c83bd10420c4c23780b306f228c410084c30ac6311c26d8cf705c21b7c67885d901363a0c2ef82cd067d011e0168b31008e2cac01680b11661011e4e78b2b164e011c5978b29027600bc2e0802d16622b1c0418625017e02f406f868f01ba0a643f887f904f60aac1988113138e324406d851681bf2cac5978b29008e04ec017810b164e020c3128a710b8215240168b310692037c594828681bf09ec06f8abb0286233c5d2898b091e0fcc34883310771037e5958b2d18c620d447e860316ce1b1a06dc67b171d011e593804681971e4c586402f805a2cc401780b1165500be595861d165600bc2ba8e8f164e16bc6708f99165e3c2c6f58b29005a39e466683bd01062db410680b30d1a158c62382e10dbe33c43728c190fa600c4061c45917c215da041cb2f056d011e592820c805f2cac30e8b2f06262cac59385af19c23e644ea8f0b005a2cc45638f611bd62ca473c8ccd077a3b841ba802f0c4a2db44cf8f7508f6011c5928d6901661a342b18c4702760b8436f8cf10bb236fc6e384091d06177c1668601033e0e7c5ac80c3018217e43cf897b186e355465c80250042323404140c39b7e08bc2b2867314e6)))) (q (q (ReplayFast.packedGroup 6 0x26ec5958865165a2b5408389d500aa0d32083c00916522cac1a98b2d0aae1fca06fcb7702d503365928701168102764a4812a81332c940fb875d195d0256480863f02c5022e142882c8113073c3e18cfa80eb2524039cb2b0aea2e840c588c501bd002659780bb020e2c94593813902b2077c146813b04fe0a84154800906262164100839b16562cb456a8b4b0a9e10941a9854302260c343c18073172601d4001842f013230bc578884b012a0dac69d4075965a233c1ae811108c501ce59683db15aa2cac592839b030218e447589910216049c23587d5029616cc53980eb07c50026593815903be0a3459780bb027609fc15482a1027201cc26285a10882130418c831b096a2cac0f783530a86143c03a81e5165a12340af8043011211e40044073820e04e45978159164e08ac59285c114e2077c14680bb027609fc1558637165606a41a98543061a19dc5968b4b15be04a410e831b030a100413c807315be2cb4595804311da320c0a780550ce217dc2f4859d011501ce23183cd16d2128c01b809500e60a2c0668293013a141a0c2c5c114e21dac67e8ca68253041c5928129165a08ac2e08a7101760f2c1c183c906ee1c744228281171a100c34085f701f6214a0bec48502cf283c500415f8982041c59285c1100604ec1468a710de61bec1be833b047a043c3a8823301fa071c0bb803d09f905665958107027208ac59880831649053e595871d165a20d45658815184217dc43381870d8d04e65938b2f07d104d634d843c81b73a3c60c894901b504b630381ec82573b8476583d3061501ee03d8a74825329c416a41278302351c0d481ed0bca08d41cd8455059d047e1cd8159040504564dd80c4822711f446c85e513aa2b7a088cb2b165a2644476883515aa04444ec8b66818f2cac4c88835018d04465958b2d0f0617144c888351221042e56a8991106a2a2206dcb1501b50426595899110d620a461040db9dc2185403480db168a0c2c7658cc2820f2cbc02d40db8dea036a081cd1f0c120cba06ecf7507ce07dc06e40f78192223206ec8c501b903ce143813b066a0bca077c5970f9e03ba06dc871068a036a024ce8f17ce012206fcb451982037a06ec70501b9020e104808281cb0ccc07240dd80da2d1406e8d3881cb11ec07240df9dd22c8418f80de81cb0c1c06d40df9a021c2c0368d39057211ec04940dd81960ae206dc06d01260eea06ccb45019721c4049400b8596002a05fc57b001502a66df8b2708b20c0a024ce8f00920144391894880c716141b04047808e247403140a7833625cc68e4045834a11ca01cc0390e460112048c35503a6024204dc3bd0c9a02ca049cf8f13b901be7cc82b080db3e6415f40698fa60c5a031c5ef062d015e1e7831680a31f4c37540498bde1baa023c5ef0dd901161e08ed68073339c76b403786a60d0a019c4d5042100c605480a6805f0c141db402d965a2b5463c402980522c9c0e6802d164e00a40e68b2b005e026c01b8b25166208241cd8082805f00a4031802901262cb40178029039e2bdc5e683f0805f00bc0148062805f2cb400e809b006200cc4a28b2b0aea39e466683bd1b520e541518d550a12294c36f8e8f0dca01146d88f751e1600bc0148dbf0c76371c60c87d305ee00e2018cb2b01362cb40238049158a20d44d18030809339e466683bd1b520e541518b2d003a35542848a530dbe36c431d85d900522c9c0e38de91b7e371c22c8be11d06177c16681cd008a2cbc7ba802f05ee02fa023c0451cf20ef46d4839505462cb400e8d550a12294c36f8db1165615d47ba8f0b005e00a45928d6b128a13945c2823b0bb2011c0228b2b165e2c940178e79077a36a41ca82a3165a00746aa850914a61b7c6d889451ad6139411d85d9026211ec7ba8029164e073402483a70d463a0c60485df059a1944300806c808f3a3c60c87d3007339e47478c1908f62c9c6df81c7039a11646688de917c230dc7cc8e83007218042e98651008d01165978b2b0aea33341de8da9072a39e40658de90722014474786e50546026c019802f05ce119c5298cf118321f4c6d88f0b00522c9c6df81cd08b2371c5f08e83007218043288b45063e11ec02b8d6b16fe11946aa804505ee121c1784057819600bc1738051013600cc23d8e791d1e37a41de8da90546119c5298cf1183236c46df8dc7164e11645f08e83007219445958575072a0e4437287d30c023c2c5a2831f005207342458c370ba60362028c313005200bc04d82e700a22c9426a8a3100ae2cac1ba82fb084a2c9c03740518052026c17383370566188418984d5084a2cac0348b270396072406d82f50d4204c41108c2300a20cb44698b2d106a02f414e88ad19c9036e01780cb1bd233341de8da9054600a4173846714a633c46d88dbf1b8e2c9c22c8be11cf20e541c885d91d06177c1668601179a11ec2d78ce11e162cac6b5848b186e30243288b45063e2cb400e8d55060203661788044819700a45ca40bd906a2b14378409b8052024e5948b94805f00a45e6802d8052073c5a48b2c80532cbc0168b31165600bc0148af70c5e0bac596406d9f323c2c44d84ce80d32afc52d835a808b0c1c7cc85e1057e3d847b482fc805300bc59580bd005200dc5928209005a2cc456387e30c422cb404189a3032220d42ff81db13b20294361806d182e) (q (ReplayFast.packedGroup 6 0x2c9a062cb2701ea1efc3e58aed15e6164460589c7018903760188b3112a10356270876f023a1712057c051165e047a028c029165e00c4593849d00a20226009871a80a32e5402d8b250276242c59680d5166201445b7877f0f022cac0098089015e1b1c5988557164a17040c2823d138e08c418e405196622cb44818b31172a0354747805b164a04ec5bf80091b520b2c005892b12162cb40fb8287036e35fc6be81bd11de23d41ab8bfd1dc23c2c05d8b6f165639e413f848d0aea0aac0938a97164e294c06d82a9093a00bc60c811700a217047b086f51696004c38d83ed138e3b2c01a818b02fa0372093cb2d09d6048e4e78b30822f03f414d841881ab045c5968ac506262c9c5958b2d02462cb44718b2b00b62c94004890b1256035441a843111da33ac11780d303ea03fc4e789fa824714944c880bb0705029e4198cad13f5017e02f80a680b7016c597411387062fbc651405b8052016a00ac113002e2cc4008801509320c9c69f411f8226045e0188b30822700a457b825e819f003400a84a8815f0aac4018b02806300c459740ab8a2614dc286800309d1021652f8991106a0e8c0768983124100d633083c5050100c601480bb006202b405785b706a600d41e58279043a07c201ac085006a05240898b24806b00c42db80af015a00a426c8034810b00a414480bb0dba2e5c1ec40358c4221ca018c02900622c9402d403183aa2cb45a58353006202ac69e8035043a0c4c59585c1134629c433885fb124212943f4403580460d4c01880ab005202ec4398621165a2d2c0ea8d3d192e033c1178035139e021201acb2d005200240ea8d3d051204ec01a811e819f2cb42fd80cf022e141a08fc8cf190102ae0188353004600a4004828903aa04ec01a80bb01560d4c59681d509c22b1440884e88157115c5938531164e27545968b4b0226325c24e80ab0931033e3478921019e0eb2055cb2d10e626c401e85c3015608bc1ec8921019f271c4be8362815732041948ba9051d00c61a9802300522cb45a580090512075409d80350176081c08980ab00522cb45a588730c4202ec08981d5089a34f41d88043014a2cac4d184a504121a4c32e86530e32088c36385e91502226401840ab947a1b5405589d508aa115c06784e1158a13a42a58416819f28f401480090512075409d80350176081c43b89fb175203fc14789e5019e08840ee8b2681572cb469e8b4b027628f42e08a71015621dc4fd8143031a138a01ac035019e249a089c2ab10060d7a076cb2b14be297459a86c905b1036e0048da9164e33840d782a314a611646df82891192223405d87990449004e0a881d116de0a2405d801318022c9a009c235165a2cac598811307de2e342ba8e8f00120a2408880bb02a22e5c0588e791e1633840d78da905460b840e88b251ad2089452986df0dca047c6aa8d2f01b607440a8828901762e5c08f8b250b8229c411a83ef171a273c00b800f002611142a986a709fa130425a81b1087e0104087849110120d2c3c088fd0bd6293206dcf6102461e0400480f108f62cb45988da9164e23f42f58459173a034c6df8f7519d622340768cd101b5048e5928b2d0187030c598411f964a1704538823507de2e3452f86f30df60df43a6838d0446043c1c4830e8227074408880bb0512054413f8b2d165620d45988ac5084a255418983ff08260d5c2108411010e2c9c1548b2702a200240e8828901e2087c100877c82232cb4595810b8aae2cc2015c02b0051042609d85e4818f259c0638b2c820f0f743a940db9a16036a06fc31915f9031e5958835094101d6747807480970c6c0a6804a80eb39e437280748127010414a80df1735017e4b4896b1a39015673c8e8f1dc23b2c0c580570dea1c140368d390572024c4388b450812027201ac4c10a2900ae004802b165100b65938b2f006a11040048b29005a1ddc0e78462806b0024594802b16562c9402a802d165a031c2a18ad5106a2ca402f87750ee61ddc0e7863910060d4c212846313aa231c56f803515ea26044c2881f0d3208e43b8403595aa20d44c88b2900be11ac31c8803024609944c6881f02aa26f401a40c795aa20d44c8805f0ee61dd42358639164a200c4758bf915ea1f042c7823f0d3207b452e852d0b76295c0bc833a805b0024594802b164a0154016810b0cf100b65958009165200ac5928055165a044408f839b0f0611ac2a18ad5106a017c4c888030c720c4c21283cd06a6031c4ea8455118e203c4738411005a2bd44c0898502aa1b144908239020e091c38187010faa08040a5847709b6049a063c35306262ca41cd878308d6150c56a883500be264431c88030a02078c0848af5130226140aa86c5124208e4063878d020e2ec43b28a09160e0652063c2470e061c042f28765018d04263c18ad5106a2ca44018639024620142b682650bca044c0844035806a088c23b822f109624a42da83b912ea025c161868a824f1184494402d95aa20d44638b2907361e0c235805f132218e440181230e5a18442b68265005a199c4c6878d137a1bf208fcb2b00122ca4015811f164904465968ad5165620d40048b2900562c94401863900aa2bdc0018043100a179408981108217110459488030b92191a083c78f0f1a2e3a02acb2b00122ca459685570cf20024594802b164a200c31c81150b82) (ReplayFast.packedGroup 6 0x2cb45a5804d158a273c31081410e02233c2d0838d14021ab4576823880bf29cc61483ae800f00a400083530ae2109c20f803116520acc5968b4b009a2b1402189cf02621cfc2d084c3039a0e4c29a82d100560a540988a3107661cfc46785db0efa11c45fb80071472087c297808680bb00a4298404d965a00a42cc402d805a00a2019c033005200042a74033973a2cb4014849d0e3600ca01aca5f06e500ce2268423005228c45398033006a271c4dd83530ae100d659285c11656289c1bb4033806600d45388b24806b00cc5958031165229cc226840d029a05140e68541021a290425b855700522fc42b58571078e14640148541089a122424e841f04fa2cec17c808f090100ce0188b29006600d4214814d028a0232019cb2b00661274014403580b205042d04033808600c45948029106a2b142268033089a108a019cb2500b2170440181410dfe0d3c2c488cf00ee2e742818c2d0692252c43186c7171a1af434080e101ce08bc0d6829e802f0e34598401586a20b5a001cac502ad0006000802904bd00065958001166202445964001800600d459280010b8226ec4018639022a01fc0348a710456096c0668b2704460d4c1d080e709c22cb45a5805e800700044dd8035164a200c31c8115189e00a40188af714e214cc066838d0cb21692000c029005a0a54000851d088202540e7892700050006034809701ae00d405280f9000208d40ae8457021e005400b84f3153613dc5938b9d02d2195451582231096211c40b40178002115c00b800f04ae2c9a00ac00108ae00a401680a5039e164c001cb1105162cb403f8993033100060528029000602d405c880f0932073c01987ef006a2c94018801500d203e400087d506e200a431c809709e60e3456786590a5900ce24c83df164d000e06b835311ce2cb4019804d0006266a026c033014a00a4595835301ae2cb44738069012e076418480f9006a2c94401863900fe0214118813f007a26c402687650b8601741a98b2d12fe022406b8b2b06a601a404b8425040200a45968b4b08221c5405281cf005a0a5403f81610b06021c0768d4b04362a0c321807b00d609d202ec05d01132b144cd405d815e162a019c0a500522cac1a980d7165a2d2c47384110e2a01a404b81d901f20a5401a8b25100618e403f84e101aa34542c18089128208c4008813f007a26c42e18765015e25fc0198d4b01da2824611864300ba13c426d81b515e102be3298684809b04fc02640a5814a00d4592802901ae01a403f8095015e1f544ea8b2d129a2caa057c45508ae203c0738b2706a6239c2a18b2d16561fac2c540a5806a2c9440180310c7215a44c085c7012a11540148457101e01a404b80d706a607643e784991362170c32c8684812b00d45928031100601fc03480950dfe1c04595842506a602940738bad164d0296595812d012e11dc42583b91021025632387ee812301fc4c882da811301fc596899101120b6c598408980d2025c01481d9010b126459685571a7d01fe03f88f5165901fe03f8035164a200c4c28987166200c43578381010901fe01a8b25100601fc0a383a880ff02140148035164a01a407d807f16620d5c118805b164d02161328b2c80ff200c4c1898712fa24343bf838d09ce16ec32b868480e334bc1fa4069806a129c592405f9326120a02dc49d173d00ce4be897f018d000e0148b2b00061c5457b88eb01ae00d459288ed158a160c4ad8a3114e600cc29984cd014a0252019c0290006035c01a8b2515ee188445789cf03021e041c68a310faa00cc090403581ae00a419c8245166200d422b81d7026232245968d4316562644034817b081900d612280351662016c02f84991a7d01a65968b4b048a1b44098802904ee1cfc46780ed14ba2c6c07f8b9a80bf00a459583e516be2cb41228b31006a00f418a812f137622741b4805f09c2266a02fcd3f00522cac205841107ca1c545a5829502622754220808500d22ea425e849f00be280408d832102fe28fc13a823705de0f445c58b2704a20dba034cb2b052a0214321816d0306308c5fb405b80522cb45a58245166200d414a813100b62c9c3f984890cf207342a189d508aa12645d987eb101e00f418a89c913762cac3688b8b06d2017c0bb864314be2fda02fcba9010a1fda02dc4c3052d012e05c804a80a30a5409884c9045900d61a98110804b2cac2ba8e8f1cf23b8460c806903450016014805b164a00c401a8ceb165e0244044805b164a00d46758b2f005202bc02880311662017c1ab80091afa347409d8b2d153a2a1c0388a9300fe001405d81b71afe06f414480250ae2109c6148113042a082c5d48c8080e303fc07e832880bf016c592803519d602bc0488b2d165e04ec68e8031166200a405d8d7d00be03fc0ad80fd01e21c6c562810107061494053405f80b62c9401a8ceb005200240698b26806b2cbc02d8b25015e2c9c0288031166204ec0148b9519f62bcc57687cb0f7e017c27080bb1afe35f43ad876116562cb400988350b2201c45968357093a1c6c1f685c1138e00d2038ca4502c2046421a405f965e2cac596883501ba03040578031166200a405d805b164a35fc6be875b0ec2014400980c500a200a405d805b164a04ec59680311662002438d831b0632074c03c80cf0bba08645768af300be22441ab8071044e))) (q (q (ReplayFast.packedGroup 6 0x17642238ce100ce2e8404c806d015e06ec04b40838376020a035c0c50052197c324806a81c7000401489550b1a215a06fc0290982050424989db0b2d0376593810d0a920be406f8469092903667858000816f00a405b815280a3059c036404b8052004c163401f99c203da00dc95500510046014801b003e0142007c04b00510036014800d001e004400e86d280030004597404b809631fa03cc02909a209bc03c80ef044100ee016803a806700b4019408d805a023201bc02d006d00d60168034802700b40094003805a000a03ac02d00e90156016805480e700b403940d7805a039205ec02d017a2cc2061c02d018502c601680b0818f00b406340c5805a0312060c02d018102d601680b4812b00b404a40a3805a028a068c02d03cd0246016809080a700b40298b30811f00b40474089805a0222042c02d0109033601688e880ef00b403b40bf805a11fa00bc02d002d01ae016806a80d300b403440b9805a2ce2056c02d024502960168b52814300b42eb405f805a017a02ec02d00b90136016804c807b00f4014409d9b522c9c6df84590155026e1fa850880a31c9c028409987ea0322037c1031659011e67086a31a5e1f9c6aa402d805a2cba018cd6b013500b60148353005a2554000402d80022c9c014802d165615d474780311bd236a40238d69001639e41c886e5181e2c9405082cb08f63dd47658f611e1633840d4822514a633c4057806e805b001c016854e812f3b8464688c480772d4c01d40399dc2174c01c8ee9020d020e462806d9ec22d1417f8f751ec211ec036407b964a1704401833a80df3b847478623013a015c0374009849602b404c4007965e2cb40678b291656001c016810a800f001c0048b2d1656218c0678b2910ce00ac592880300b601a404287d507510026003821d00520d4c2b889c700b62cac433802b164a170443180cf1652200c08287d512c9001e0678b29000e09240158b250012037201bcb8111d10026003802b019e2ca459286ff01062caa003c02b164a29c400380ff06a600ac59280cf1652200c2e08b2d165600a4271800908aa115c066880f035208ac0c28ad5106a09e420089c70796140c25584a3046600dc42288c30692094c5934037819e2ca4015822b164a00a459387d504ce00dc02080d102d900260038353165a00a406c80090ae20c6c18c80a5164d00260158b25019e2ca440185c109c62cac4e388dd06ee232c07183490c6230b40c987d5171a049402c400786a63c2c0158d6919c2089405f8b25019e2ca44018ecb165a37a459581a90456001c0e78009012e070c4ea8441019a3dd4678802f1ec2035c6aa818b15aa20d423d807b147a34bc52e81ff030a296c6be8d7f0eb63242003c0cf16521f8c0678b29005608ac5928a7106a6200c2e08b2d165602e41a98029138e15c400340b9830a02e467e8bb7161616943ea8b270bee07342a18a8b02c903660fd8b26819b110429d40cb8b1a0d5409940b9819e2ca401581eb164902be5938dbf0d2d02ae4468be11a1637a40028cd080ff12447ba4047808e001e18d8006808f011c003c007164d01ee7478e79004a0274037c6f500dd01b6382806c808f39e40188de9005636a40118d5514f60a8c169839119c203245298cf10bb204c459585750052000478583150172276c097803d1d1e3d8460c8b2d1d9611ec41a8d2b06a602841e48bef07063dd4213841100f636f4446807f097a09745f08949008e330437a810300dd01fe14a8131007a05bc0c184b080f704c414a81cd00fe01ec05584e113aa2e2c3218a610fed01be382806e80db032c036406f81b201b201bc0af006e00a2004c77900520024594406d819a01bc03640e19322172a053c0a71659022e0e3808a81bf0d4406f40dd819e183206bc7711655016e6318b2a800f00a41a9800700b503360668d3881ab35ac592802b0279034e6b58b25005636a416540cf801200a2066c2b9000e0a9a019c033166100d601a8b308007000c598408381062cc2037c00700dd031e11e8b30818b098459840c18d262cc205ac2d1166102be00383cc814b001c12b40a1800e0b9a04bc007042502560508b30812315fc598408f91c62cc2046c3ef1661022620a8b30810b290c598407f800e0e8203dc0070fe501de1b98b3080d70e2c598406991fa2cc202fcaed166101765798b30809b2fa45984043877a182c52980b3054600ac6d4403b96621e0447e85cc80672cb421283ff149e2cac38e8920800f001c59740199656297c00c4007800e2c9a00cc5a90031001e0268b2d158a010c4e78031165218845a5805d03c204dc003821d06a62cac15985430a1a090459288030b8200cc5388ba9098215fc23888771842320416880ff1472268429785e7026a043c21a858902c21d6464c403380622ca4026805d048200cc2998137165a00a402186210c9e00ec026805d04822c942e080311652200c650815c8077057459285c11006273c087803b13c2016432a858902e21f541c685eb0ead017602e80079656001c02f8a95153600a400083530ae2271c2a78b2d1696013456289cf00622ca431088030b82201407488cf0b422802003c0071649017e014800106a615c44e38033009a2cb45628043139e00c459486211462001c59288030b8230b402f80311652200c014800106a615c44e382b30a66) (ReplayFast.packedGroup 6 0x2ea45008387003e0152002c24f00422cb40148033164e0364006801b0016000c4ea80a1016204c414a8d551dc236fc17185051bd2010c678802f0002004414784c9171e32345078ce1019202bc024806d012e0af4765400396562c9c01482410262127438d88cf0036003401980d900162c9c5968029001e135c0118003015a02e409882951aaa15d473c85051bd20ef415182e107221b9441a800104b2280451f806719c20014012806d012e068a007c029164e090424e871b1461000e010803301b22c9c596800b001a006c0148023048204c46aa85751cf214146f483bd05460b841c886e5000202c40568ee101a2010c24e8cf10e363064012800300da004c51f8a3d00ce2b0c4628615001e2522009cb2d005200cc5938001026202b4120849d0e3620d44678a00801f14240574003965a00cc05688350002135c5078789140100060118b27005200046458b151aaa3b2c0078029164e000424e8439000614ac00a400f9eea003c00984c700362cb4010800b01b235a46f480b11dc229ec15182e11b7e00ac0598bdd005a01d2007cb270052000424e871b0da6110c00a4001801e00a40108023098203f414a800114ca00fc0a084ed00f5003e01180fd001e2cac0008b2d0042002c0148b250b820024538803b04561f543638b8d044601ec5db85b109ce19c404981b30a71003e596800e800700a45938b9d0da500062bc800100522c9c596802118fe131c24e86d30076000c0108b2d0462005c007c08d1655000e051800280032c9c01480010042006c596800b01b2131c407800f093a1b4c38d85051bd2001c00e838301a603547ba8b2b1cf200c42928ecb016215d441a839114a602bc00c8ee119e2333c03a40038df200845968033015a00ec11880a30006088c04486c1141a0f5c5954033814a2cb2016c01b049e02ac272402b9bd233c400d8a7b0546294a00ec029164e131c24e871b09ae10e401580dd096d00161278b270052006c0d782a30192294c67888c91bd20014282807d04510026596800780422c9c014849d10061704595804d14e2007414a8007001200b41ab8069008200cc01a86d7008a02540ba40358042001c595800900d202343d04033800200a4005802114e2200c2e0813702620fb411580c701d6271c3638184800f093c00d800d005200840038b2701b2002c0588b2b0aea36fc1718e79077a0a8c52986df0dca00740198025183233846aa80c9052a3b84056849d106a029402681410dfe1c043e480851bd2033405789490c2a04ac01a80fd0982132c4ed83a501be3b2c03c84d109fa323403f8072806b03640148b2700da01442958484805b2c9c127802100360034000802901b2002c0588b2b0aea36fc1718e79077a0a8c52986df0dca00740198025183233846aa80c9052a02340568a71093a200c2e08835014a0134004835700d200b40108b270052002403488030b822cac3e585050b2a031a016cde9015e252430a812b006a08d436b835907da011404a8131005a271c0b9806d06ee2ea45098a00806b008436384e68013093c00d8b27004200a4003800b01b2338400e8d5501920ef41518a53006602c47708a711b7e0b8c73c86df10062cac2ba804d00ba017c01a85051ad2002402c8d2f006e3b2c04e8074806b0084595880300d500ce0148cf11bd204ec06d402b89ae237c015402d964e00a424e84c70af204c438d8c7f081e063c097402b809e2c9a010cb2700522cbc6a6401b9b52001e0058006801b3a3c005c001165e002c00680b70096006a006cb2d00562d2c59580a516522c941ba80c10185002e0148b2f165a002c189808f00b5002e0168de91b520034057802d165a00d40158e791bd235a46d482cb14a633c40058ecb0376025c037802100c61a8c6708070801b00ac059400b81b22c9c0148035093a10940158b25005a2ca42e0800d165a02945978803001600ac6b48da905962cb40168b291bd208c403b80b314a6027c67880af0105002e01980351dc200ac0168d691b52002c1658ecb1bd2294c6788305010e02bc02b403380da01dc17d854916c21c0431a80ad006629c459580d108e6008c2ca8357021e2e9c040806100ca024a043c09b1659020e01a8ee11d96015e29380571cf206ea03bc0d9001a0294597802b00da02b4019822b010a034201acb2d005a02c45944033964e00a4006849d015a0294189802b164a200c26a8a0f143e28942e0847306fa05045a589fb14022ea414784b3007a2d82016cb2d015a00045938029019e2cbc18981c701e60aa405d813b0402022c0898251051200340528b2b106a023c21280e1010e087c07f84bb0036012c01e80130f6600cc0158b2500ee00d404880a7021206e4065802d0eae06fc22e82b5038900b6016845a801b2cb40148b27165e003424e859701c500ae5978029164e036418a8b2d0056083405a80b11dc202b424e801d165614146aa8a7b015211646d482a31b7e07cc6f48cf1060a2d2c052813109be0c4c76582951522023c61180bd017e096451f8a0f19c2019c73c8099191a17640578ba1010502d60148b2701b22cb4015820d062a02c477080ad0912127400e8b2b0a0a355453d80a908b236a41518dbf03e637a467883051696029409884df06263b2c14a805f00ba0efc1d98c23017a28c42588e79016a096451f8b610986)) (q (ReplayFast.packedGroup 3 0x14146f4804319e200bc00180011ec20234002801704622d847ba800d1aaa001a006cb2d0042023400286fb002d001600d824f164e00a40058b2d004202c424e847b1b7e0b8c2828de9008633c4017800300023d840118d55000a00f45b08f75000f14240074005849e00340148b27165a0364005801b004225146aa8575016236fc17185051bd2010c678802f00023d84002800700a635ac156802d17ce39e401289490dea18540958b4501ae011c01c400f8036002c06c8dbf111a0152002cb27049e00840198029165a002c06c801b000627540508d55106a11ec0588dbf05c614146f4804319e200bc0008f61000a) (ReplayFast.packedGroup 1 0x6597800116562c940048003004200ec59640038042030c59640019656006c1278b2700522cb4010800b0162127423d8dbf05c6))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 19, ReplayFast.get4 done.1 0] = [0x2000008000000000002000000000000000001010000000100000000000, 0x4a00000800000400000a000000004000000089010000020200040000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x2000008000000000002000000000000000001010000000100000000000, 0x4a00000800000400000a000000004000000089010000020200040000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 19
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000008000000000002000000000000000001010000000100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x2000008000000000002000000000000000001010000000100000000000 (by simp)
  refine peel_all [44, 76, 84, 157, 207, 229] 0x2000008000000000002000000000000000001010000000100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000800000400000a000000004000000089010000020200040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4a00000800000400000a000000004000000089010000020200040000000 (by simp)
  refine peel_all [30, 45, 53, 76, 84, 87, 91, 122, 157, 159, 182, 207, 229, 231, 234] 0x4a00000800000400000a000000004000000089010000020200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
