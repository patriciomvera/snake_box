import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xe615429813) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x129822))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x11018f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b819) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc59833)) (.fork (leaf 0x1ae1642b847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da374688cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0x15224444809) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1da1b43284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e460881)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722d44c839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3785f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1422744c821) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec4e89b)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c4578a9)) (.fork (leaf 0xe616c29813) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16228448889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b839)) (.fork (leaf 0xf617c2d84b) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x10817b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2e45a835)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1de3b4758e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623c45883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d855) (leaf 0x12589a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x20220430841) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021e43b839) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3946a8c5)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4578ad)) (.fork (leaf 0x1a616c2b853) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a224447889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf61742d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2844f88f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae15c29847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346288d)) (.fork (leaf 0xde1a433863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1d42a815) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d439865) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1a432845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x2022043f841) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b435865) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642b855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ee1dc33837) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x10f19b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842c851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1742c855) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1151c7)) (.fork (leaf 0x1ca19431845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a625449883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1722dc4c839)) (.fork (leaf 0xf616c2981b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021f43a83d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744688b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (leaf 0x17a2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62d459893)) (.fork (leaf 0xb215c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d432835) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x6d05a)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14624c41803) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43284d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642b849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021e434859) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2844e81d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0xd619431843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23646a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xe616c2b853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61dc39833) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e4748d9)) (.fork (leaf 0x14224447889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d88f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1642b817) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc39867) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4b893) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b42682d) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc32863)) (.fork (leaf 0x10d1a7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1aa1742a815) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x1aa2644a893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xee19c2b837) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc578a7)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1642a853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae31c61847)) (.fork (leaf 0xea19431825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc54839)) (.fork (leaf 0xf616c2984b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2e45a835)) (.fork (leaf 0xee15c23817) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1dc39837) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3345688d)) (leaf 0x17a2c45688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1d432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x6704e)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642b819) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021e43a859) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2744d81d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c631461883)) (.fork (leaf 0xce19431823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c437831) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1a233c668cb)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe615c29813) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc31833) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110a1f)) (.fork (leaf 0x16224446889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2581b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23bc678af)) (.fork (leaf 0x10317b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43584b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2e45a895)) (.fork (leaf 0xbe15c23817) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc33837) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3746684d)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x14620c11803)) (.fork (leaf 0x110197) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623445883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5702e)) (.fork (leaf 0x16a2744c895) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742d81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2022043c841) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43b875) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2744d895) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023045f8b9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10716f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1642a845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0xea1b434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc60881)) (.fork (leaf 0x1a626c49883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1101ef)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ec35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2d44a835)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c4b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (leaf 0x1da2f4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae1642b853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3346584d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18628c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b819) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744a81d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c634c61883)) (.fork (leaf 0xe619431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61d439863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb615c29843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61d439853) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x12223c46889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642a849) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e638c59873)) (.fork (leaf 0x19224444809) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd219c32863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1642a815) (leaf 0xb8569236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x20238460881)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3783f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda19426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f85d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec4f89b)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1a61cc2d853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec39833) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea19431845) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a22c448889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf617c2d81b) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722d44a835)) (.fork (leaf 0x1ae17c2b817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x10b133) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1bc33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xfe17c2d857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19626c45883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba3344e88d)) (leaf 0x1d22e454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d633c658c3)) (.fork (leaf 0xea19422825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21642b849) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2744d81d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19631461883)) (.fork (leaf 0xce19431843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc56891)) (.fork (leaf 0xe615c29843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61dc39833) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x14224446889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc5a839)) (.fork (leaf 0xf61742d84b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x17e2844f81f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xee15c29817) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc33857) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3346284d)) (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12620c09803)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11e23445883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e3346584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x10c145) (leaf 0x87)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742d84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2022043e841) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215c2a849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842c821) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e22c457891)) (.fork (leaf 0xb215422815) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7c881)) (.fork (leaf 0x13625c49883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b839)) (.fork (leaf 0xf616c2581b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d452835)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2744688b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3544e895)) (leaf 0x17a2b45288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c29817) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239471865)) (.fork (leaf 0xfa1d432855) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x79072)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea35469855)) (.fork (leaf 0xe21b43282d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642b849) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a2544681d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c632c61883)) (.fork (leaf 0xd619431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc568a9)) (.fork (leaf 0xb615c29813) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x16224447889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2984b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1131ed)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x14227c4d81f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xae14c23817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc39857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1161a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x10e1b1)) (.fork (leaf 0x1aa15422815) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x85)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4768b1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe15c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842e859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c457891)) (.fork (leaf 0x1aa15429845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca1d432863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13625449883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f22e45b899)) (.fork (leaf 0xb614c2581b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e27c4781f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae15c23817) (leaf 0x11f88e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xee1cc33857) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde19c23827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2444688b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2bc4f88f)) (leaf 0x1da2f4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ca1d432825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e43a839) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744681d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x10e1c5)) (.fork (leaf 0xe61ac31823) (leaf 0x12a824))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1a224446889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45b899)) (.fork (leaf 0xbe16c2984b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x104a07) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x13e26c4781f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc2b837) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1a433827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x18620c21803)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19623445883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1722c454889) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d439835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xda19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5b036)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635469853)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43b869) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba354668c5)) (leaf 0x1de2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457831)) (.fork (leaf 0xea1642a815) (leaf 0x11b806))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x116a2b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e470881)) (.fork (leaf 0x1a62cc49883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x114a27)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1dc33857) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3446784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2344580d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee35c5b897)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea39471865)) (.fork (leaf 0xea1942a835) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c698b3)) (.fork (leaf 0x13224444809) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1942682d) (leaf 0x134838))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21e42c857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2744681d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235464859)) (.fork (leaf 0xf61d439833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cd44b88bf512dd0e861f784a4873f22c459841ed83da2cda1cec55f175615821cdca7907132a4c1c3c92714c10e1659a838317520eea1c1c3bf16690dee12b867e86eb187c59d436d8a7a151405f856b04110da659681870baa08421b0c229106e1ebc3d3435d830e15621accb3b106e2b84564435588de11ac1044215842a2cb21a9c98312fa08321a8c4f10c4d0d364f5834c869f103c208820283db07b44e6834d93de08321a5cb2f0cb2029c1524349826604d41044347965e197405582a4868b10342058202868725d459a41ed966e27240f689cc86630fec1fb8202865b0f141e5820886573f047e8427384e63882194c2731c3d0c6e1398e1c862b09cc70d41bd837a34e2188c1bd1a6d0c3e0de8d34861706f46994309837a34c212ec25d1a550c1e12e8d28860b0974693430384ba349217fc25d1a4509861308d0c85fb098468542fb84c2342217cc2611a0d0bde1308d0485eb002c67e42dd852232aa168c29119510b3e1488ca685970a4465242c78376322213bc27718f10b0e13b8c7684f309e4635429584f231a2133cc5b052a099c62642c1852a312215fcb2b122d0af6593890c85472cac3e142a189722ce214fc0ad09ba049214ec9af1672135424e429b880e080a14ccb350ba60a3619f83b684eb02cc10142739c2a000470b421184222cb2137c125005a04aa132ca35146e081a030cb33071a01841ca40998e6a026459b42619a0208a4681425d9a3e34840c5c18b165d096e6878b891a2106f669682511a5d045e6778ced17023312083c10719b1002e0058ce919b206f40058271052233a408b8c9b195632f40058291037633a408b8ceb19a2334c6628cb919520a6464c41bd995e2dfc658411799b232445b98c9280170a6c08b8291195a09c464f828d191e09dc63f81bd04ba0984132826f04b6002c7e78fcd181d002e0058c1c84b7096c615426f84e630d2132c26f188509861328c5284bb097463141bd84ea31c208bc29104e206ec13b82791982330c6578cb11956326c64e8c91191631e4635811704ce09846258c4d188e30ec0de8c38822f316c08b8c5485370a4413881bb19aa335c6628297197a32ac64e8299991232045b58c82852f33146578b7b19610a5614a8c37041e30e214ac26118750a46650822d194509c60dd828d191906ee148829504e2099c1308c5d18be315c6258c4d188e30ec0dd8c38852b09e4636429184ee31ea146c28d04f209d4637428d84ee31f213ccc650006319a13bcc73043a31d213ac25d04e2318212ec26504ba3142132c26f04ca3102137c27304de30ca139c27304ea3f347e58c0c84eb002c60d427384b630a2138c25d04ce313a12ec26504ba30fa132c26f04ca30c2137c26f04e23f2c7e48c0a84e3002c60c426f84b6309a133c25d04c230f212ec26504ba30ba132c26504ce3f247e38c0884cf002c60b426584b63092130c25d185a09841328fc51f863012132c00b1825098612d8c2084bb09741308fc71f8a301a130c00b18290976611825b9652307a005cb25182100260048bd1001509660048bcf0015095e0048bcd001509560048bcb0015094e0048bc10015001e0048ba1001500160028b57000d09460028b55000d08b60028b53000d000e0028b51000d00060008b4f000508a60008b4d000508760008b4b0005083e0008b49000508365958b27168508265948b251681081e5938b2b167d080e5928b29167907ee58b800a83f32c0c00541f7954a002a0facaa3001507ce512800a83e3288c00541ef9242001a0f6c91f000d07ae48e800683b3246c00341d791f2000a0eac8f70005074e479800283a323c400541cf8f9a001a0e6c7c9000d07263d18002838f1c7400141c58e26001a0e1c70d000d07063698002837f1b4400141bd8d9a000a0ddc6cb000506e600386c9000906de00386c70009068e00386c50009068600386c30009067e00386c10009067600386bf0009066e00186bd0001066600186bb0001065e00186b90001065600186b50001064e00186b30001064600486b10015063e00486af0015063600486ad0015062600486ab001505e600486a9001505d6351800882c31a7c004415f8d3a00220adc6970011056634a800882af1a4c00441558cf600220a9c679001105163398008828317dc00441318be60022091c4e50011047e1aa8004823b0d4c002411b86a2001208cc34f000904561a6800482270d2c002411186920012086c3470009042e1a2800481ef0d0c00240e38616000206ec3030001036e0d180048187068400240c1833e001205fc19d000902f60cd80048177066400240b9832e001205bc195000902d60c980048167056c00040b182b2000204bc157000101fe061800480fb0304002407b817e001203cc0bd000901de05d800480e702e40024071816e0012037c0b5000901b6059800480d702c4002406980ee0002033c07300090196038800480c701bc002406180da0012026c06b0009011e03480048063019c002402f80ca0012016c063000900ae0308004805300c40004027805e0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9440d245f984aa17e2109c213165901d60018074860308a43d342a985522cba155c2ab165d0a9e1538b2e800f001c18042ad855a2cba1dcc3b916691aa61ca8b3287270e4c599438f871e2cca352c95116651a8e12c8b128d43255459943c187822cd21dbc3b716691a7e5668b3a8d3b22c45984699959e2cea34bcacb16751a565648b3a8d270874390457591662cc22b8c8ad16610bee4548b30859f002435342798ae215d45a240cd85f6033467b8cef027633b2069c0d31671033634982cf019a09e46658cb3059602bc2f682c3052a17f41608c4516ba311a349c2cf198a332413c80cd995e0334658469191562cc2347c665030e06f2346c0d701aa080a345c2eb00aa049233fcd6d101e35ba21bc3ef06aa10da33ec4fb040519ee065813901f519e64fc8a01168d19de03282088ceb29945fb8a5c8bfb17f462c441388263e52339c4131f250b3e1678ce28bdb17b464240af815e3252338c1ad035e0a6a337cb330082019c1c7451f856e0ad45998209063a147c1ca42f586c60d9c1ad82f514b919b659780ad05d60a9232fcb37121228344e4465b92a62cca32acf6f0bca3dc2325c28117160a12324c5df0b962d12322cb37096e12f4599890913a119060b780db05050f3674483cd1d1518ee76d89f11db918d6599838d02260e3a315c81d047a083400282088c4b37ec1388df88c43373c6d98daa8c3b3a244c28e8a8c3727ec5a3449d967212745bc84a68c2b2bf419d85628c1b2394454460b867e158a302c1870ac10e46599839516b60e422ffca730b91086610c8b2c8b0b0614597458395b62b545a3448387de128a217c4a3175e12721eecb3506b613642c243bd9526017c52e42f595262cd2179c9ed13d22d1a168c31d0ad61502163c10116b603f214bcb2f015a19941524291965e0acc156427196620bcc4748b2c84c310bc59d425d890627c459b425b877a2cd20dec5e30b0506ee10786d4820f2ccc4938a7112b104160948b71025d036674483dd1d15002e12d85ff037a097413b8d1d04c20b44163800b037609c41488cfd19da33fc6578297020a32bc67680d9190104166448c9d020e32bc67681051921041e6558c99195232fc668810719c90b1e1638cb905ea045c66642d185ea045c1688cd119ce002c67f45ff9a76351212dcd571aaa17fc12d8d468bff09dc68c830706220bf669d8d4284ef0bf42ff82cf19ce09dc1688cd28bff33ec1678ce119b233e46778b8319d90b3e13b8ccf199a0a5c13cc267196909de13382c71975099e16785ff0c0a09dc13c85fd04cd18162f68c868bff02bc64b45fd98aa017462b45fb9c0e001c70445f79c82001472145f59c9e17d47278e5106ce2ce22facb330bea393c59c83731ca117d659a892b1ca117ce78584e11e1117c67b284bf1ecd104e2098f910c6a3e3a209c413167517be7d882591f650b767dc80091f750b461638cbf05ba02bc1388c9a858f0b442f785ed058d17be0578c988bdb320404a8c828bd738d41a08e32854b0a945974215965a088c0278214815f32440578c928bbb083411682088baf00041af8317061917265328bf914bd16d62be85b48b8b1f1c50f89188b83249c5388a6287d70fac4c28b328b6b24dc20f41c5965a1ff40e681c5041916b659b85ab17fa273a2d5c9c7166d073659684b1039a1ff22d4c3ed07c608222cbcb2f0cca165c2cfcb2f09ce02941044597965e05fc27445939db63b742298a03166d164659684b10ffa062c0e682a28b1b2cec5638bfd15990a6e201829a855f0abc5974585966a0cb410480510709043622d810d08c1160e19f85588afb249c59c84b7166515e659a84dd00ae0eda2b7c79d0419147e59982b3056a0ae410483df0a3e2d122abc2410486080a2aac10b0411151e45f88c3008603ea29bcb6d050514ce15a816b050914c602181028a530d24104803f020514860c282a48a3f2ccc2d583e107291466121808080bf24cc49a820680bb017c02e8b2c8a2b14fc288c56b0ada0822287c99913460832286cb37139a2fc44e744eb93922cda274c2b50559139e15282ab016e139615b820889c7024c07c44df93fe281410644cf94e224b452f44c584fe2d9c14144bf8b8229ec59944b982da0e9a258c7f9165912a62b6816d0a8112862b6816d0a85127e19f8b3489370cdc2b584998ac62e3c2ae442184a215b40b6823503490fce1f9842080bf017c37c8b34891b0cdc23d845c88273e3c7c8841315c62cda244c8c51155121e4968a3514bd0eee1dd8b3488e335cc6c4446d9b7e0aec6e0446993a22cda22cc6390505086e596821b171e085222acf7904aa3dea229cedb08e23b72228c20d120a2742227cb6f0251112e59c84a117721272223cead1d851116549892714c1110e78a82531e2d10ee5498a6888633e6c21844359672101424e44338a02186a12bc2571f4910c612b8fa2883b107459b442f8c4a2e6c30d442589a22cd2210c6310c3d107e24f8b38883b10c45d2843288372a4c53044199e9615bc7a644139f1e19047c8441192f22f644bb440f966625445fa894e84af3e7c12b8fa088172ef425243ff94f2249c53043fd9092211c10343f59776127a1f8cb31118a23943ae88ac838f071c103421b84362cb21dfc49d16710ec64bf8981168d0ebe2508b38875b2bc457b8b46874f15045d285428747)) (q (ReplayFast.packedGroup 6 0x3dbc2f38f708f6f159c5a247b59672128c5d8841e8f6336746d947a98f522fcc3d946e396661b8c3d847b3966a1bbc54983428f6329e4350c65b17de1a823d4cb350dde2a4c35747a78dba081a228cb3703da0d3439884508f4b0d3410689050d791e8e59b890915de13aa3d0c003047a20923cecb2f0cca061c3364797932226345a34795819e03441014323864a0c8c59b4793966616dc021838c8f1b0aa45c682aa8f1706ec10341f5849e093439a41f183e207d45a341f78682279c22d41f583ea07dc530478983be2e1c0f247878496092439a47858b6e05c43c281af03b91e162db8171062e1de40ee46db8db606ea3c1cb2f056a05ec1574779835a080a0ecc69b0d5e07640e247778dba06ea3b8c4f509e6080a3b6c03709c51dae10185570ecd142e51c850b1675123659782a9091a0ad4104476982ca060c27646d1880e033c368476782ca069c2764759952629721c9c38f17460e4a3abcb2f056e0294154467d95be1a52311c2230082188a157cb2f055a2dd415744f989f219f2271c2d909c51d5617282ed16891d4e5e1853a8ea300dc06881a900651d3e19e86b88e9b093c12682028e97060427647498a12141c10147478b7e05c43a1c1db172607723a0c21f0446082239ec09308591cee59983210b7e0e3239cca790b911b4605580870da11cde59d8add14521a52349c7630d25131e2638a0d166d1cd61bb837904051cb65188a33040d1c9e51889130d810c96192890b16651c967738ee908a63b3c7588eba8e472cc445e869c8e431f9434e471f82022da407d471d8cca06142ac471b9d6e3b4238cceb71d951c5e7478ea48e2b398c73c43039cc639fa161c2c306051c4e6e28dd88bbb17746d7462b9b3236ba30dcd991b690fb61f68d8885ef0bdc6b245ef9a9635922f6c2f71abd17ae6a58d5e8bbb17742f78d9a8bbb0fb42f68d8a87db0c242f58d7486130bdc1848d6085ef0bfc17b8d4c87c70fb44c4899307c617722fdc815046a18aa2f9cb3111ca1d9445445c59616243a2aacb0b104d099e133861a852b099c66e82950b8a33d217fc26705fe155466f44138be6104a22ac4550bf51c462f985fa8e1f3d1c7ab470d9e923d52385cf471ea91c267958f3886373be418d47079db23bb2382ced71dd91c0e76c8eea8e033b5c77546ff9d5a3b1237ece851d351bee7438e9a8df33a1c74e46ed861e39ba139cde504e51ba66f382728dcf36ec6e846e19b7a374a339cd911b49002e0058d808c4b002c6bf461b99ba0bfa133c61b04ce32da30dccb319950b767d482dc86233e9c16e43079f523eb217ecfa71f5903360668d68858303346b3400b819a002c6b542778582353a066c61b05fa0c4418380cd04ee346a30dc2c11aa517f61608d5085bb3eac16e42579f3a095a209cf8d082517ee7c584128bef3e2433945f59f0e19ca22acf6308a917ce7b08454872b3d7c1ca45f19eba0e52194cf5b06510c6e783831a862b3c1418a44439e06110c2f98f0e8887110c78d430f9c620c3a185ce2f06150c167168304860738a418142739bee09ca17ccdf505f10b2e6f982ca858737bc16145ef9b0e17b66b885eb9aba0c2617b8d4885ff33cc14a42f78b8a17ac18482ff1a2633c417b45eb9a7634f22e2ccdb0aab32cc66340af988e02ba195cc45015d0b7619582dd0bde3eda16ec2dd1f7d0cae19585550bde3ed22aac2dd1f79115622a8f770be23db222ac4551f010e561ca8f750be23daa1cac4551efd0ca61948f730be23da2194c4551ef90c6e18d85f31e250c6e2218f1e862b0c542f98f10862b110c78e430f861e0c542f58e3e862b17dc726430f8bea396a185c30b061e17ac71e430f8bee392a185c5f51cb10c16182830b0bd638ea185c5f71c910c162fa8e5686070c0c18285eb1c710c162fb8e46860717d472a427384e60c0c3128e04860717ec70942f986520be43128e0285f317ec70842cb86360b2c3128e00859717ec70742c3862a0b0c3128dfe858717ec70642c185820c3c0668d1706090b0669d8d40852b0a54185830305f2345214acd3b1a7d02be16580af0bda0b0c14a82c10bf90c3677f82a11df90afe0008b33072a01842aa830c8547062c1a082a30b8a0afa273c4e7165d146610e80a70a31057611481b1030205722c9cedb1dba164c30d46458966191236fcb39081213542174081843a021c040460b8cae182a36cc5c914ca179459a46d7845213d40b3815c8dab087406380a7010114de15a816b0a6e14ca1f9c3f31675127e54a8a93093e158a369c21d01560202368c21d0a3112e62b684b889d32cbc0bd84e88d9f002458c46a780122c62231c4611756118a2ecc5d90012135c34386a688bf01e4035845e8d9b11945b8845e8d97044c08e8540834b09442b6817d043e05b40d2462383be2e140f0461f9676188c5de861e889f113c096441188222cd2364c8ad1661031611680c48d8f1ff459646c590062cb2361c7ff165910b62168b368d83000447f469b92de2cd212cc2590d35129e2538b38894b129459c44a389462ce235fc8ab16611af64e78b368d77272c59b46b980020c3235bc9cd166d1ad64ac8b328d67255c59946b192f22cd2357c973166913b6114815c885710ac59b425384a613b2356c21d01010e361c68b328067083c0194217842e2cb21c5c38b16650d5e00283568d57) (q (ReplayFast.packedGroup 6 0x284597478d8f1a2cba3ccc07900fe0a02039c07300f60a022b7c021003e006427287cc8297008400f814a87cf15bc3cc43db9d120f6c74543d79d163a241eb83e7121f2cd430e8b3287d73a245da8e8a87b70fac1ed8b34921b016c596490b895e2cda483cb3105f62f8434e43738ada05fc3fd436786e60d9c59a892b166505263db8149029e144208dc11b041101de13e8077050523fe6d98dc891d717542af8bab11d523f631f8093050d225e66288968f9b0d243e644e5856a139247dc559022215823b6c4b301a21db247cca8b15220bca47bcb3b0cb2091430f48f580720e3213cc137027209e41a443bb966a096c5d383ba91e7140c3a74521965e1994290451f8a3e16c4599423b846e08ec5a248f1818e0324101466f8c6a19bc10440f591263cd2078c0f501e209f2477c1850ff51cbe397820c91db17542ac48eb8baa1582093c12516ee049a471c8e31661147e28f8b3291d30144227451f872600fc28f48e3917a1afa470c83515c22b4246fc00308f6082246ec1830ab1236e01f886091af02fc2ae48d5965e0ab45b782a8842f2cb410b8b610431234e16c827c81ff00fc26080fe91a32cc441a88bd0d21233e53c8a68919b0b8413e48cb84e222cc597442d898210b2461c03f041122ce05682a491630bac10848af918600f407d41d7915609bc0868208838f07040eb81c6915b1964335869e915704cc051812a915303e403980fa914735b46b78235114308f4104489f89ba1e6e056845a8adf1e6c2b741df96660c842d8838c8177077405d81de913b04dc09c8b449137047c104489980f601cc13d426b84da09ac29e489782760bfa3e1c6330c4d1dde3b286f30eed10ae59b8093085618fc5db842c8f770944106465596720e845d9848286470c8c5994575864a213436041ef966e07bc35d44138eba15d213bc7bb1ab62cb46a3822704ee358c6bb431b8caa104a186c30d06350ca632a832888870c3422145fd8f7617f2161c7c105850c163e0830486171f0418546ed8f821bb2160c7bb05810bde3dd8276815f02bc3dd82f6819b1eec06645dd8f7602bc2ee45ed815e1eec2f643ed8f7602bc1f643098f7602bc18442ff8f7602bc17f41178f7602bc08b4673801619ca388c6550e21115632a8454872b19541ca45f18caa17c2384c7c30e110c561868314912b1f0c79348938f863ca2448c75f0ec2081a193c0cb095a03f2192c325064e2cda447c6610ba2136c1778687059d223609a803d0201222e3af876104c922260c284ec8b1f163c25f8a60910f080c14d833d08b5221659885f311ca081c3b182fa9107077402681e28c1b183459848818412144418e853e90ff163c25f8a6090fb061c156475b8eb606ea43dcb37040e21c448084ea90f31d6c36d487788da373243ac0ff16b203f2439c6bb17de1ada438c9ab135a081a437c0cb02551d1e02182d90e8d0f8e74483e31d1521b623a847d168921ae1af8365040510ae59b80930c7e10aa241cb390966120a217c42f16711e7e677879f19d921a65978665030e0a9a362cb2d11ca1b12433c3c707922d12432c32d066a0f0204cc325084e0264275486381260254275486181f62d9c07f4855811a0adc14247f38c7e1fca429cb310ae21a743b283fc90a30f3473e8e5d1ccd0e8659c84b30741213e12b85f50862210a426c9251252081a425ca7914bd129e59c84a70f6a0dac3ca484596720d8c3e3c4b707eb0fd41d7462594e2299a005c7bb0c4a002c1138d5880170b0400547c39e42142c79147bb9a1e05cc68846558caa2cd47b887bb10491f063e087c7166d0c3618687c31665210e7d782dc8f4b1e9459b484180da01ac07e483f8ab215740ba87b6907b19fc6a3483b867e174c2ac482f806e16cc416c17103b9179e2f385d514c11b3619b846b0d9904ee677813b19d920ae01b803290532cdc192873309d507be5ed846883d707bc0f586ba809700d40258032904f17542d347ef94e21fba412ca931659208e18c881a90432cd454986f70d35196e32d81eb0d491eae10387b90f55206e19d86b88987206c50a84c31665206e5088b368ff31fe459648178a220e72041c09f0105204e59c836f1023134424e480d8ab2158419b80c3041120261e982088c4f19643134807813a020a295c6650a551a9e57b86a68fe7024c3f3452b86821fca14acf3f1e9d099e0be856d0739045e133811705290cae2958560815f0cac02280ae9007399c73e480181fa011c07c441d966e023c237841c844f35b41138d6e89033b6c2408edc8fff08243a087fd807a1e223d4cb3513061ea23d5c2650f5519a633486590d2d1fee2ae8ba90ac11fde7988f3e8fe71edc2ae47f1811a14423f7c4bf0fb50b1604682c50c951fb66b6881d1add1f9e0b8827c8fc718cc31346e393061b8a3efc4d50fbb04b408683488fa728d43e944df9db6137c76e47db82e2150a353ca8f0d4d1f5e53c8a5e8fab0cf42ac47d392021b023e8c5e716591f3e1b8836b04051f3605080c48d5f2cd43578bf306851f2e0318102888b29e422247c99ada20546b747c79c460c9c71247c39dfa131c77f47c19c460c9471247b78ad21eda0a8c34901f5052e6778ced0296054410447bf8602081a2fcc33d093108be11785f88f57081c3d583008f7b3b4c773408381061ab23a8c0590ea11ea63d48b348f77) (ReplayFast.packedGroup 6 0xfb208bc9df022d11c650d84708ce7286c339400b9436002c6c88da684af288412b4431944210c2537c9711d5129b650d8d8e94d3286c6c64a4f92e23aaa026c541149e0132531c05d089d294632186330d29293e2a78756887729c451489270875048e0918b448f47282c3d14805809200ca01dc03b100929360b886330a7904f6173813d1271292e50e882082ef05dc2764a4989aa10d20a2c53d028a15023c9cb33096e1e4a427ca2108aa213a2c2c5851195291e5398a5e91db19944764a41965a1bdc54986c6947f062c2584a3d965e1a3c5964a3b897e297a51ccb3b15be24ca518c5bf03b928be5388a2914bd046e03e80650235289e1968392855f2cbc0c382ae944b2ccc2df838a933705c44cd4a238cca2cba1f5ce7307d639d2510cf970cce3e62310cdb90c41287e53c8a648b6b2ce41b380d3077e13442da8b348e97059c3a54a1b9b06091c6c24877965e36ac6db8876848f091c59746af832a2cd437a86ae943315145c58540942b131c5994a1380c60822508cb39096e2492507c8e510a513de32e84f6940703d47a143f3967619741f949f5919615c247ac4c111e91de60d787788a6f14dc4fa49ff8e260b0a4fac4e50412024414249f38c660a0a4f5c17105b221524f1cb39094a2ecc251442b898210aa4f0cb3909b2032c1d7492596721364485c0cb09490c264ef8cd902760c22357c9250d5d19b632e866c912f254c4d3890b094905760b4815c85ff277c17f889693bf32bc0698cb093bb367c6d9880893a71f4474045ab966e282c39985aa8fb716cc3ed49d18196128a4e7c68916712736496892f040d272e0b8896c9067080c418c0ab08b513de27b8689080a1f8a3cfc8311066081a17fc2ff022e1e7c66c49c9812a024c35d48dd8e920cfc46e49c7939204d44e383489393218401f8511138a08224e3c511138910ae59b83210855271618e82d1171615124a8c4ab12a11eee23d89ff0f75270e01e802f03b52706104831f06d91c7e09a871e8f3719943cd49bf867e199444f4691966222fc34845a99d1216a474549bd859637246ee49bb81820822366c4b906aa1b3423080a304111f060c286d685971f0416542c38f820b0a17cc7c105f11ba63e086e884e71f0413949b989aa0fbc056846304de0d520a8c63f02e214ec5e1853c817702ec0a849b7966e2b8427549b58406059c4d947bb8f7608224d9c7710a220e9a35cc8e50d8d0cbe19786b8900b035c02a8032839f1ee418081cf100926be19f860b0172156238fc03d0e3d26965498a5c8acb061c2b249a388ca01c422d49a18cae199c34f499f849610340548080908705bc2b685428e4b3aec76a8707061a1c2c3888257108610c42fa85f11ea23d0c07a83151dce1c944cec63b1d8d266e31f827c933312fc51e850b0a79265e378896e92372cb4377891a93272cb437b88e50399231e74489931d1520262368dc88c5f18bc12c40d99d123a2c06c88088f4b06840db87a4917322e44638b46932b1bbc40586c68e5f1cbc59b407380e624424c8c08d020502de15580b70549263e05c85628e5f1cbc0f6456f811a15ba4c6c07b055523b60c388ec93170ae41598b44930f17943cc4981814204ba46bc17f11ad25fe59782b502fe23524becb3507822d8c12d48b7916e236434e483994d62a2c5344837906e20e410342959e620a52287ce890a1e3a2a4bdcb350bc6016c1db4979826624422c3c5e50b0e29924bbc5e30f3125d605684d508b51f066f582e11bd103363e080cd12e6358a066c0cd1af525ce6b68d6f1ab62e5c6ac49719d42254c74f496f8ec21b6a282c2410a0a22224b6c09305b209f44b5cb9904f50796017802b03c91e6632c835c844b1d8c3b28206844308941108b4480d701cc3cc806b018925a626a826e92cb06f42f1833f12c32f0c2ad495f805a018c109495b9a8e17bc6bb8d79044e35642f5495985422cca4abc4431dc63b9431d8ec70e3125565498a6892a7102459c4951896a2d12370c6e11b6e36aa19cc011002e0a6c19c84d108b5253e3b1876504c9224e06986be860b0d24488404d8a82078c0ee804d0a210b2e165830485830b046bd47c1819a35f2187c8931e6d0c2e18587c1061e39c2411c30b1cd91f461858e6a8bcb179459a8a990fa1206e00a881a8647066c51a805f0aea0c8c36043f786d60fdc411473d966e18fc39e48af917e22ba209cb3111ca104a4a3ca93166a0cfc2f28558928b2ce4268835b0949250e27988228fa724b43e941f78cce07da393c9b10e4d1a4e419872b0d251da60d387688c0b19643024879925e21e21edc05507b521ce4398b368d4f286c35346a18d422cca2ebc4f308060cf42eb410b821604742ad47af90621ebc180439387262cca15ec325057917be2fe85ee927302840954921897e248249bcae10d2d24ce41a869492632b7459d492b92122cca18acef50629249602f8b3486b32cec51b835892471bdc258481b8e92206a2ddc5bb1243159c2a2491f94522b7434c491d934e2cea43cc6f110f11d6e378875a9237202c361491980ae04b2351caed0d45245e27e84ff04051c260958b6102590c36186870887b703240d4882a87af0f5c1ed8b44922b0c241f68471044e3562097c12b16c604ba035c06b00de0a02488c08d058d22567718443912a3bcc22147cd804200642b8827109ce)))) (q (q (ReplayFast.packedGroup 6 0x29a23e0c95b14d11e8634e8be30d7d1d2e74a8a6e8db70cf410145478a8e1a72336c75d150918b632b840512ea0cf426a80ad0cda0934127868d0d16221a312cb3b04ca24ca24bc7b7092d16f628584f11265155609c84f10c520db22a7cb3907de12bc252454b8f8e2ce22a2c337041114f60bf8208892f18a4193439794521892193c545170e14fa171c7cf155d09662de862d09760b8c12c430f808616fc25b886b072d0a5e5708b3a84db249c1b38296816302c41614269834e1d2a12fc4d5121507964048b2e828b13544e8414390ae216435b4131861e3d0a058c5f70e2501367448e8b118e2622013c5e5028a2cbc3328b31167226642a586750a16013409880b10486009c5978b99048e179433a8a35146e089444282fb165a09c40568868804f28c426a80ad124e221c43f8027004a2864254812d0ad60d22098c04d028a2cc44cc854b0bca19d4285853d146a05c459c8b2f0cca04c402689990bca051459886750a96142c51a8a37165e199411281430bca19d451b8a35044a142c2a58171165e178c1b98b2d110a2394542884907fa15c44e686f105c2298443f86b9039a16445358a1910aa07443e2856b03ca08220a1cb35124e298443f8a6b143212a42a7856b0eae08243ce8b2d1326239437b89f5148216440e881e50f8904c64bf879d165a097c4938aa710fe2864098854f0ad6296c3ab88d5119608240ba898b04d209b40a183271116241c36d83fc84bf2cbc332897f015a135459a811b067e227c290818505ce1d5c3fd883f0a22050c1ea8051089e125c1c241e58aaa1e82026c9990bca05145988675146a28dc285817116722cbc332804d048e09045cc824304be05c45978665044a18344b882fb165a09c424d81a510d202943a081e50411097e26a80ad110e28c44938a61154e12fc12f803703b901362f28145133219d4285854b02e22ce459786650f822ab40a28b3113322b442f28675146e28d4112850b0a9605c45978665110a23944248571139a0b8453084bf00992b463ce8b2c955b25fc08d892714c22a9c25f8a19009a153c13488d49463199459a8373023507960f2821a823702b426a8665166a0cfc19c85530d1a015c1b8811b089d271e73e8ac693332ce459d8b2f09e218cc47b49519592298425f88308a7b05c42de863d0a79153606982fa8a97179451486748a931354556447f9db63b7423b847f168912d60218a3084c32cec32b8260884b05340a442e584ca19d2148cb2f05ca0a42182cde105f10a5e2128434828b2ccc2f28ad1096a2ce456d8ae30a9605c452e8a610a16266450c81450c7a04c42a6854f060a2cbc2a482470eae235414b8511056605d441f804112a20f94512430582e20b4425489c705b2032c1824ae395b617945644adb96722b441b38ad68a93152c2a489070a162a3c2a78a188a9305c459d869514a220142a4853a896b2b442f2883115922b441b38ad716710b6e34084b505b5074e0e981ee93e705c44f94ad79666010c1c64ad18b7e2cca566c4d509492b2e6bb8a68959329846008a5c906721ac3a74553853620ca2a5c5530a962862418c4f11499206e2fd8d6e881b10344184345868a206c1014abb86ce2aea563ce9314dd2af6175829e8f8f0d6c3e34abb871a2ce21efc3df131510de049843695730d9c5574ab78492092c1014aaf96721014408c81116710d9e1b38b3884773b6c76e8a2108fe11dc11d4aad8152116a2bfc57f1e992aae26a868d085d0a0613f8b8505012aa62388d9e954f19d44cc8a60947f043427247bb91ca248a2fbc4710c5510c676d8edd09021eea194c3290bee10c2502ce691cf91eee50287ba855328fc1544aa59d2629bc75d43d39d120f4c745450595ba141208dc38302361172551cd6d1ade228c116820c954309145974a9f9d9e2252165cddd05950d5e104832d06ad1ab62388d9f1b65021604286ac913711944d1889a850f139414346478c7a2d120a9c64702a61192034c0690f9d0b6e16d862e922f18cc0b885bf122e14f254ec5bf1499160606a80a9024915fe2bf858104112a6e1a0845a95332cbc0568b2f13160b9c15343f587ea2ce254ac2d505be21b2547c27111962cbc5cc80ad054d2a3659c80cb1089271e06584b7143215b44e34995932a2cb2379c0a30e1106ee11282070de606ea3a5c24d0e952a1e2278a87024d2a260568126950f05d444e4745844a2a12349c7450d252a16472860d17d215c2541c3cd1cb911465ee845094ff12ec12c47178e2a1c5a4f7c9ef10e50e3659984b7071924ce59d8ae1126529f659888350d7d29ee3c1859e89db05a4276413f814604fc23a80c494b7153c14b47979d121e5c74548cf924e233a524c89d020920766ac881d16591b6e37a86da903b17b440e484f8dea06ea261c4c3075d1e8e1ca884e8e671ccc3d142ad93160ab2510c4810412237e76d847b1db92076238883d1229205676d8edd0902237c26f4505921213aa106c815103a08320b2c1650a0919ae33586590d31098620282608d5705fc35549df94b61a52402c17113bd00d601a88049313262410645f58bea10c2314c6290c5a2d1250dca491671277e3218add0a7925c617086be8e4b288439249159436277c48a471792e21c5a37fc9710dfd111e4b88446815f277c05745dd93be286c2ee45ed93be17b21f6c9df1436) (q (ReplayFast.packedGroup 6 0x454233436d84120c741b64b3f966220d43914b3d807e04d407d42c385860b2a4aac26514f22552221cee5088503fe1a480fe87c300fc272405591e2080c02a810487bf0ad415b83df07c20fa4104497d966a25fc104832d066a25f258ec3cf1315085e5968741041205f410b408f811e21d24b7c13312dd088e10f82230e820cdc58e4b2b91b2239c17942d385a60a0a587cb0f16752ca603e806d08c12bd62fe8b2d1ab6358c57a422b901e08ac596429980ba1bdc14c4a0d81a60efa4acca0d12b12c9e3328466964b0a6c3cd4b238a221aae10484e50d5506ee02f81ba9643134419f89a2963f0d9c1ad8a2f16650b2631c82c8963b226c24c42c385fe17f46b18acb0585140e19e850311d92c6e33286d102ca221a58cc33d0f352c5e59c8953019612dc58846f3965a086447d8740899b1b440b2873483bb1b4426640e782661bca072c0e501ce077258ac08711a52c4e66c813b0bd91f6e27785110fb51b963b182fa899b13e4372428f9cba1332145c28f0516049205cc0db01720a9a257c2e102e207720efcb33095e077a140c247106a0a02060c0b501820a9a417c2d9105d2c4659c84d513c50f7600c801b003a0f72540c18b06821562352cb3315021a92587c65906e9016628883350ac5014e268805300b20a6c44d45af82de15b429f44e78f062c0427342df95ca01aa16ec5af0d060b7c16e48d382e2234a042c08504052c361228b2e810b2adc4788084854b02a41524b0b87fa1a52420c841122201f422e4b0985b22772583c0ab15d52c061e28b00960b111c3804b0385e20b3a1eac4e507aa262a580c3330781233617088cc80d71394035820882bb09040ae4aff811a0312372c2030aae0572207ca0b0dca103a57ec8c504092bee1758b2e840b224435f41e983d2081403a4937967620d449b48cd92d6233248fc91f16752be6043828485930b2413d42cd918a1d7436441b1836606c2164c2cd059208223b4c2490ed12bd61138aca935f195c4d74ae780b60bac5734af38272094a040c24b01012bb6046810080d702340354aeb965e19640c382a490fb2cbc32c887c8f3f22f43cf86be8bbb177459748ff9b3a23fc16540138cae004a4c0c13313012ba60be856d0ff52b9615a8ae4822703dc089897c95cf137454444e78776167a04ec09d09cd0eee02983cb077506c60d8820295cb05bc2624ae3906a22f45684adb826624e2568c6bf17c61a7217ccdc905f12b361b380cb09aa15f425248339066080a55dc50b14b92abe51b890a8bf71f442fd4a6794e2249c5334aad808612dc07d4aab895a13244f14309998a0c22553cac114b92a1656086748b572fec2d54a7f9d2e1bfa38cceb10e310e5e493839694df2cec278865706e9293630e8e5e9257242452646a592561a92266cb351ce6187438b44a3967212b426684a294db034c36f4a69895a1eda52dc4b7128924162c082028e5f24143974a4f89aa1952482c90503dd20b616c882c9487135406589e293df230434e42dd8c7a29fa12bc25705b925be051812c8ffb290c598423b944208ec3fe47938dea25ba32fc0950cbd1cc639889ee8dab208c740424f849e1b520d6c2e1111905960d681648067015c019431196660d8c3c942fd85fa0c42206c65d0819292e39484ea9487045c17f8cd9198a104e45f841293eb21ac20f473f822e17aa2fdce8107cf3a5c41b40059ada35bc3e488a319b217ec00286f7143a1cfc3ae88e507cd277602184b701f1255e38d895693a3047c199845c933f244c3e349999daa3b9a2e1cb35165a23942e186f7122612c40e487449313013c288497189aa02b4384468b8d1a1a2a4adc303158e1d2c30e8e750e2923de278863311ed237641a888b0d210d2e597803b0406093c1a5481b827a1eda2aac133026e04d42aa43df93160f941ef434b965e0bac1a546ed903635b2375cd6d041a35ba21acb3909a210d2374c6eb0d8d0a861508b388027004c00788dc84db09b459c430b8dd20c2a139c27306150c1e13986ec84af095c18342fd84ae0bf237fca4f0dfd23d65278ec0906f293c75f42c1858229b2066c0cd14d90be66f182f8904f35e45344437896610da3e9caab167118b63168b2e8e8b1d1459842e385c62ce23d5c8370f5514c617085308137026c59c466d8cda2cc20a2c145167114162828b368e67249c55d46b9950a2cc2357c8f51665170e5258b348327064c35744f7848a13da2bac6b9165911be237866507de1344052833f08cd0c8e0cc832289ff06640cd8574835713bc0d585b3104d130e2618b3884d313fc13442598d02096216dc5c305b5161e3998b36818f031c4cf44f3897e161a1fbc4f307ed1dde49487768f8f26ac3e942c38f8e2cba0f1c1e30585242e4e68a6091d3227443748c7826a23a242fc85f10ba21ca31bc63712d9227e04386d490b30b6428e4129869204a228cc2e10d7d00ee1b2803a8117022c28c4857880a2aaa404c24d049e21aa04dc4051599021604d80848aff069c10144c386b612dc5088bbd13c100ee0d4803a881715fc7a542a18542102c26147e7967210140a247c79b5627723d2c18b151d1c4e5228a4303dd0f7e1ef84e48bbb197453d452396660bd42df8ad688a311443d2451d8c661f9a1d4c3a907560492238c4710c35078e2ee846d0e25078628e852303c62d640f0427784ee) (ReplayFast.packedGroup 6 0x212442381ba8d6709dc4628b3083e712dc1ad89e0837706ec51a83bc81e32ce40788247173e2cc2078c0cb10f21dfc3b987810efa2cc4306899b0d2222ec4648849108e28d44968a5d10720ef45488b350fe605c426c8b3710f62b4c4808643168e1af407881f3075e0d6c3594b9f91ca241a5cec4d508060efa5cdcb370b5a1adc1928804972f2e6c13b8b971666000443c899a973723145984b979672032c25b835f172e135459c4b97880612923b3cb3509b21d9a298c2e10a6214cc1a4499182662642235cb33008616dc25b83630c69009e2358115004e2cda5b1c55713d6228a58bcb2d1ab219fc56748ab90ee0c12296c52d0a6a0e323ddc7bb165904162b5856d0692135408288ab1311171e2e385d11689207640e862a85572cbc052806f05552c1e45d88c9168d2b8e5b582088f33226c2b14111965a18143cc811104311da619a856b0abd1bee28487688df31be437d83eb1d0117ae17f85ea95bf1a043428b4492eb10144ba48b1965a061c45841e583ca0b2a56acb390e6a1272232c0f7022a1192567cd6315951eb60ca81970336211c3d64acd8c7e2b9235dcb3708d2256435d4a738f9e2c4233bc0fb0c6a19da11ac74303b608d4520478d84f21c22154c78d055129a659c8acd14222cd2521ca431671291e25d8a6885cf0b9c4744a3b966220d4472854c938b271427240138bc6004a509cdb71b99271e5b5889a88c32cd4739861d138d01be037807f08c125ee6b68d6f1032207c5a3473b95261cea43ec4d1159d10ce2198b3a84332cbc0c38b6310fa2bac03782188ecf2cd419d897a830306043b345898a16162451d49a1939a038a491cb351cea036437e490d816a079a1c1cb3506b60e0a25ac1710969222656a8af10d2d1cee4918b2c8aef12fc2d88a64865f2ccc26080430e75087e10f878882ef0c4c197416382c605da2b9c169111109e613c85730aee2272426c207109a1e4a244c4891661238e5838b2e8fd30b8402180f886d305fc2b041b1965a061c2ea8503014a06c41b447af8cca221a3cfc5c70ace157a396c4b9170e0084047442b88562cda36ec49b04110d4632b835086bb2a4c596833d06b910ce32b84328b3713bc2cd855e8d4b2cc43528a731452291c2ff8a65166a1b7459788bd106a0e7c13888bd106a26ac39681950f3e0e7c56880d30fd2243414f472d838e238a36ec6a51452291c41a87af038e238a207c40f16651a9659c89ad15be2cc441a88bd11261afc57184bd162e2ccc36e8a330e5a071c35246dd95a2269c59c84d50d3a09c44a989a1165e02b40eb817f151d1a9636e86a48187030c509407b848a1312036c06d00f60a9a4afcb2d0bc2061c4af4b95848e2b4233bc8a90cee0e4a5c9cb3909aa153a102c2051661086610c817d04112e461bc803492d302a44b44b898966023a5c3c4b908492e161328b3a87b70de41ed443596720dbc21a481789de205a5c1cb3b0c6213c458746bb8d7607bc04a80f890cb19642788372876b219410443b381962182092c3b5076604925c0c247106a1fca5bfc4f108492df619f84dd08cd1096104851108492c360c38b2e8bbb2c342ee492b864a24aa5bdc2650fad047e08a811f0a752dde59d85010d120982047c349011e08225b8c68716e1077e599836303bd15ee15c857a96e3134c167457b8af60dea3f9c2d90fe52d7e59d887112652d5e19f871c812318fc0484b1f867e2dc24aac843174616ba0d1cb37033a068c1a689a70d751e2e3a88b2c8de3081c378878a85830b046b680cd05ee351c5ca8d6e89cf139c59a45c38b862cc2291c6750a4520ce49389548e5f2cdc505872e8f870a6c41943ed848a1f0a161c3ed05852bf657e8b3090af215c59c4b1196ae2ce2580c36f163d12be46284ae95c7254c5884acf96022cd2555cae3166127be5558b38859b0b34598441388262cc21ddc3bb16691cc63988b3691bb27bc598469f91ba2cc234acb3b0d3e2ffc34a44fb96be2cc2200cacf16750226200808882bb13ec0ae475186e21d42568cad11661227e121889e91ef23dc59d469393521a4a5a5cb4b15e92dd600e801911452dce011801f11452dc6332845c86bb1794332835c947f199424d42b1947e0ac25b7c3370ab9160e2c18696916f22dc5984b6d866e05fc1a4427594f22982071ca29169d00a6071802904e92dae1e08031076d2d960568968947328a451c479f8f3e2cc2585c5e514c90e0e196838293772c2c59d421984322d8c4dd4383966a0e0c5b283c0941f283c59847b99526233a3d6c7b90f5a1efa4cdcb3111ca0ff44834691966220d434847a39e9e3e0c3d1455f8ac62e442af46a791ce1a9a212c31f064d069615a81a484ff05c431f896b1335052659b83210e79051e0a48425028e1442048c09104fd2da659a86f515260e8a148cb2f048a0a425b3c24513160a0a5b1c219005e08425afc57117d20bea5aec2d902e220b45c981da96b72e4c1094b5981a612925abc4b312492d565388043166510b659b8321012610b25a9ca29148d0226044824e8e0f3b54383830d0e161c4412b85f50be23d447a180f5062a114c7734b5185d62cba5a7ca7114bd2d36598875d0d212d2e565867f0f81263e4c785589693171c2e8889c91df1964477480d8d122ce21b4c369043200bc4064b4396662cd408983c50721016602c82089683))) (q (ReplayFast.packedGroup 6 0x20c104406992a6269c0298b31008226ac5628ac100d22cb403a85b5154e179406984f1165a099c32b849b1672096426a81450946194c1a48b0d073a15a4523822105ae0ba4003821300de262204fc2e115a101d659c81ab0a02195c45840698b6a2f8c06982290cae2ce437b8a930eb2073c2808435108a2ccc03480d30b32286a034c0690b4a1cd403a849b04ce283c17087ff045a027c1a984d515360d0a03ac2290e6a1694280865714821cec0c58b2f073a23ec43c81f50ada078404188a080d3034c50d4041966a2b140758953166a02ac1148953134e2b145608053166201d4020865716722cd4268833f08b6184c3078601101a1e8454282e10bca158c4c7889b02e22dac034827c815713c405540eb90e213c42f98a3c81572ce42688657015628341e88a3c81570dac1b88ab70fc501d64a989a70cae2ce459a84d1067e01d411480ab0c1e2034597868f081a2cb43e78a3b0efe2ccc54285e5093e2dac4c7889a80eb2cc44d58953134e2b14438822500ea183c2f98a3c815708a432b8b3909a20cfc22d82e301562cba03acb3909a2083c2f982fb165a2cbc13888110cba0dac3a682690f9e129c2a98795068e0ccc0bd807480832ce459982db166a13441ad820104e223945978b2d0cba09143c1853309ce0aac1c184f30bd20ccc2cf8623008203ac1c7420196720aec1ba40eb89a212ac27385cf04020ab206fcb3305b61974342849307be0e3c354804108ca167a03ac7cf06d61d44268865d0aa61d34369880707320e9406f80eb00e913de0c186d680a72b045628b39165e014c35f8b2f09ee21c410789a71672135431680ad16351afe3f28ad08c5b26b45978b3900a613dc56089a7077a2cb40c3862c80a72b0459c89a7135a254c59a80cb00a513de59788bb165e2b0459c86bf09ee1ce235fcb33165e2b0459c87e5165e2b0456286bf0cba184c40685c90e421f841388301031622ca45dcb35134e254c4df47e58fca13dc2e446bf94da1afa029c77f00a62cca458c7870fc5212e43586768aa3238c4354053967213443a0884b14f20d9c55c8927139a19d430786070bca154459c82290c0e183c3a08ae900a51546596849f128e26bc2a889c680a7182c19f80530a190a3e1478b3290f717942cc8a6087f722f453e406d828e2cb459782ed030e257c036851081170fec04542c7858e285407e487983ea189a41ccab5120d0ebe59c84b706c60eba412c9cd0fad18462528611075d10b62168b32857f0c5c15f481f802a003455b8b1490270d9c4938b1116691dfe52d8b388e832ce4202880d1025194e17886530d0a0b3a03ac74100ea082206dc0db0989120e59c84d509051df613882a48ee700043a6476b80b62af2024c20906920124227475b9666010c390867702da1d0a3a5c987104914c659685e3030e14c4175805b16b50d4620283508e2b12b408a8af28ddb05bc27288fc8d7b089c59646b380620194227467981462ca43844655967618cc2788245161d1776563874b07d61c52299c3c5079617720a4cb3709820522298cb2d00b6178c45840f18bc603c2291c33b12ed14362e48a5f06ce03c2257cb3b0c6629ba24ac087161111ee16c853287b705fc2b6855c87a32cc4423860c876f091c069860c86eb12dc4a242bb81a60bea152c4d502550a361b384a4850b0aec597423f8bca175456442119676269c49b41f996b608420f6ce75166a1be437e8a830fa107461b3835b169e2cca0ddc7cf16d5047e18e820880f705ac03d40f387a22c72072c0e51a8e231459840f1966a134414640e59672039459d8633080a195c2788aa106e903b609a803d020503960728b31118a09dc3bf895301da22fc47289071336091c4d587f3166d03b63ad887906ce29a459940e596720bdc5cb80f1023e09dc0dd8d591ac62b2c59888bf119235b46b7881f03a2032c3c0877d09aa195459b8b2f0da21de416e882f09f2155c4f586ed0b6603945cd80090cf103963bc88bf1ade35b411f87810efa0b840b884b5095e20bc27c80e5166603cc076855716c62e6c28282850d9611ec129898a83770f6c0ee8b2e823f231459841138cce0a92078c6b316721dfc3c0877d05c22cc445f88c504ee23944838849108e2cbc0dd8b3509b2047c59c877f1662231413b88e5120e212442381bb166a2cbc45f86b301e20d9c4e68b33096e22ea078c77f1662231413b88e5120e212442381bb166a2cbc45f86b3167203c45cb87730f021df417b875b0de2099452f8a5d097e17940898a5d0bca2cd426c805b03da061c3a88495113e1dc43b541ed876e0d04360832515ae28bc3e38151166d044e6ac8d6315961f243f6811306e2125444f89eb0ee21da4451411396e62dd425f8b3509b2032c0898a7116662d0c25b85310769044e5ba87f302e227ac0f688a30a22190c089853a823f02b408f80ad09b2032c3c0877d160228a44d083a116662cdc28684c315ba247c0fc84eb064a148c5458a91160e27ec58f411f8fe62cdc35e81710fe602b459a84d904ee12dc1ad85bf117621e443d8643163e0f7408f82de8d7b2ccc43c89cd10f60ff41328a5d15a6240441c8b1f15221af44fd8b0691772ccc02182f70e8e27ac1c98d59078a358c4518aca8a63023429846b38ee6091c5988489173e09da078c6b3167203c459981f3166a1dfc3b98b310c1a) (q (ReplayFast.packedGroup 6 0x42405742e99d3220da171ce9911e90b2e74c86fe8583208c37c42bb90463a0a158c7d10df10abe3e88e82855b372c16542ab85823682154c2c11b45002e160800a819b03346d0428d819a368a13cc0cd001509a648a861a84cf2454315423f922a367a111c2ff0bdd088617f85fc822f045c2f7421b8db2143210cc3b51669085e5398b38842b089437841d186de0742105cb9d1671080645f87e883ff09042b941fd8c7215ea0fac4f107d906460c78191031205e454c41f394722cea0d3c1a709ed07861b3887a81ab0fec598408b81aa022a0e7ca330f59060612081808363035c5c841ab92521e4a041cdd505fe17f406680751696020a094c0a9167223dc5974083810606aa054c1b10152356c16081cf15ea020c6ea8273060a04a20e7c117155633620d8c0a91ab60b0413b80831baa09cc182812881cf190c33440a981ce397c5988dd5106a06c445e87fd0bfa03340f981e116722cc40d8883501960d8c3fe85fd019a375439188d101521d843af8273060a04a458b87eb04ca0d840e7880d16be2e4c59b41f395560e7c0548273060a04a45a58b1700ea1fd4662869f143d0786598883503621ff42fe80cd1baa3314555807501522d2c0d541cf96720d8c06584b7075e2eec20f41b1966220d40d887c1022e0bfc66c8b4d198906c66a382f7019a37540418273060a04a20bdc6e102f506ae13981290609060e493875882f722ac1394173952617020a9c50b14520b42094cda310ed039e0738d4705ee03340548dd5060d039e07380cd058217f46ad811705fe33646628b310eba2394462857082232cbc6d5846d0dcd043e39d8b2c8213045c2fe40eb945217fa073cdd5060e02a206fc1f3167103765978dab08da284a05bc18712c902ae18e8390815336ac597800b08da1b9a041c00b1b461b8203accd9027602ba037c349020501a659b83f90291014e37682088083190c3198400804b2ce44a984d500a6203424e8b39004a010402989a712a6032c26a8b2f0cba02b40fa80b703ad014e02989a71672135456089ad12a6288c0558953134e2b040298a231672135403489a506ce249c5998083067a01bc25b84a480d3269c59c802509aa254c034867913460cf403740699582014c4d685c900d229c4599804112a601d4054860f0a0e1f4a054c9ad0082014c0348075004a2b042e48a71134e2ccc59c803b09aa254c06f80a90bc2173410585810f86080c06e85f902a60b6c0658a4881532ce426a80a90036007402780cb025102a659c803b09aa02a40be81ff0412160423287c281532ce426a865300761f542b0806f10ae080c34080a90f19037e4d389531672135411189ad0082014c03480750436013c06f804f1582014c2e48a711666039c28885f881cf269c59c8b8f0076010426a895310ae080c30980a905622cba06fc217066e144424c40ab965a26941de8367124e08a40418b33067a1a3425b84a4810725d459740758452060c0d3850900be08fc37940699582014c2e484bf0082269c59c802509aa254c27880690076175c037842f0cf2180411184a106da013c4b4857f043501a627880250082269c59c84d512a62ccc54285e504ce01d419e80690dba032c33c407589e21264065810480df1bec346406989aa085402781a703522412029c9a712a62cd44df8b2e8083269c4a98075134e2b14138804105f6195c34e82e101a6241c59c802509aa2b044a980690c1e1a14340808300d2180430789a7158a09c402082fb0cae2b042e484bf0d3a0b840698b39004a13540298953124e2a1451787590bca12845968b6101ce126c3ee87ff015201ba041cb33096e2ab404d828d021e042413c82f5154e1f7459685e502fa0e7203acb35137e2cba037c1a7035207f43ea820280d32b14138804105f6195c34e82e101a62ce401284d500a62b044a985b5094605143ac8aa709762cb42f284f105e20ba4073849b0f6e099c3ff81fd073901061388b3909aa2b144a9880d05f6283428086571161009656289ab16620094112804104e20bea020c02510e2083c02089ad00be2b142f98b2d165e01a4037874d0a060d74553406f804a21c410789ad158a17cc5968069165e010402f865711c62bac0d88aa70bca0d742bf811080d3185c4718748804b13c40208ac1004a12fc2d985c8804b00944a983ed165d009603482290082269c32b8ac512a6184c40682fb07a209c45968b2f15d60294012806916720f445968ac505f62cbc0c3861304e22bac15786810d0a195c264844d0ab217344c54025844601bc5968b2f030e238c32b85e506ba23ec1098025043101be5428aa70afa2cbc30982af167208a432b8b330aa2129427480de804b009410140699662010432b805315822b1459c895301a61d745f1809f00d2184c307880d0b9212fc03a8ac1008201a440685c9097e1804307861300a6034c114865712a6126c041857d154e179458687d500de2d72041c9a70cae01a4307849b16622b04020880d0b9212fc59c86810d0a18043098ac50eba027c5f180d30452014c4a980ab0ada051c07e80fb007a00dc10480830db6117a055c5f900de1d0c0b9830103160e742f28a85154e0d9c3ad4075965a1bdc5498759150a0d9c2be828d165e2ccc0218aad11520e3c31a8065041208d405e88d7089a0aa2037c4bf007a00dc5aa82030942) (ReplayFast.packedGroup 6 0x2cdc429894f0eca269c00087c70cea0a641a085e5006e156c101866700822c52059cdd5106a2cbc2368dab1b2a33140308849108e273403a8d9d1b6626f40d289ff0442033406e83050166397473382bb145e014406f80210816008c339811106160ac47968eef114a229c1238f59037e19fc1138b2c837f351c3f98b371d62111c09d851104ce3364429894f0f8e267c33a8341166a39d42f280d91cfa157c1f38ac7041901d61108213066608841098acb1a8e01d44a787d6834b037c01088351b2a331411080cd01ba19cc0888dd5060a0c2c0598e5d056221244238061139a28bc79680511dde2ce428881a51f062b0c27886330fde297a0d2c0210816008c7ac8e6705760c0c4ad82cb05c60e4431f831f086d037e41a8d95198a088406680dd0ce604446ea8305061602cc72e82b11092211c03089cd145e3cb40288eef165e11b46d582471eb2037c205820911462b345728eb10c66111c7c181bf1b3a36cc4de8e6704d6037c5978849108e01844e68051041233140f581a51ab109ae15d80b1034507ae58985eb129e1f5c6a341bf8442084c6a381a5162d068e181895b05d23aec1db40df965e20d412389ea816702cc32188351092211c03089cd0c7e2cdc4d3863d17162ce425b805101a62cbc12382d900862c2455685bf13d6055c52f815306922c8c33d813712fe08cc06f41579296253443140b39092211c03089cd145e014459c80d3106a2cbc12382d90086125458485bf02e20b7c141831d04d614ec285811d0fae0c3c059882c80c3091c41a80d300c2055c5998b39165e21244238043085e2c2404a81a3166616fc02182d91092211c02f84b7114e034c597835b0a620b5433b8459152605fc0d28421037e1b1a0d1c3b9165a068c55883bc83472cdc4d38849108e017c4538b2d077a11645498a35037e064c0f581a287732ccc2df849500860b6425b81a7034a212a1c9c4191b563d641c88ac71cfa399c4de8db31b3a1e741a3cd59068d055e59c8b33096e2cbc59a835b05b2010c55685bf02e219ec33b8393026e0b54141897f079218f406fc66106c101865998b3901a620d45978849108e091c514815707722cd41ad84d901be225c03043b9877a17242ff8b2d16aa2d721dbcf3d0e0e0e421dacb3300860b6425b835b015619dc56b82df0c86144c335837286df0f9c17483eb1cf9089613389fe80a32ce4069805106de01441128b2d1672034c4248847139a0a7c59a83bd152611645578abf1562064c4a0893f05b2218c446436f966600fc25b813510c10a7e4248847139a229445380d3106a2cbc123828910a6253c24383bd05b21f5c33a84bf0bca00f40b887f303b6270c59b80670f8e0d0412dc25b17620ee2028c225165a2ce40698b2f1092211c3ae888b11220ef44d88b3500a21364359829f139a28bc2438675097e17941dc83410f8e1b0459b832502a10a7e1ee8b32844b00f445388a5165e034c59c8225166a0a244298765129e0a6459983cb096e0d6c1c784f307750a664248847139a2dec24384bf16b90a2626c88c6844b2ce40698b2f108e0894424884700be28d452e804f165d089611282eb16c909be59784e509b225fc46a82090692061405080c5040508361c884f11f05056e056826e8203015c14f40ab96660f1405540d7966e26b45254045867e13bc1da80450a22174c06b8b31067e13bc1da80450a22199441d818b016e2cb42e988e516720dbc268810f16d5035e26e805101ae0dbc59c40d787861acc0658b38808b023459c80d7008a2dda06bcb39111e13441b780a509de0cfc3cf8101167213442e984ef16ae0a6c06b805712dd040659380cb027a0efc252815b10d9031606b8918808b2ce4268836f0cca02dc5968299014a08b4277883b03160cfc1da879f08b6091c14982890bb22cc447286c5076e12c45298a5915a2241c17082dd028e03141638101122221b402280070cb6083222dcb31167213441b78665016e2cb414c84ef1076062c47284b114ae116c4f58b3915c220d43a089330d2a254c590445f955220f411f445b966e11bc59c41f9896e2ce2027c5e515262cb41758187009e07e222cc2650eb110d60cb819910922bf21efc51f07be2cca217c4b309c5005e59a8017002a1f3c3b3441f856e14444e243e58c72191a1f0c4ef14310f1e4b389630d690bee59780ad0f3a2e644344223848e09c417d421384462b2c41389730bd500c6033803107ca1d5410943919d622cdc79e8724857b12841b641f983f22cb20e2c6d110d5068e0e2859103461f142e282bc85ab2ccc15a82b7065a0e441c7831d07c1055e2df8b3280c328a459985bf16660d6c25b806115ca0b5418e8539098a0adc0ab84e485ab2ccc1ad8ad682af0cb404ec03f07250186599835b096e055c29a8041171618e428b85250a5a01841c8866700720f141e387fb06e60614196885505aa1924433861502c20274101440189661cf21fdc22715950fb6268835b0a9d0f6611385f687ab2cd41ad887c87a318fc4b643b58ba6157a1d7c05b09610e661cc83d909c90e6658e83d487070a3443b43759b5217da1b0cb45131611621aec543174614fa08bc1171596209c4b9873e868f04246b18827162e351c39f43339a8e089c58b42f185e22cda17fc23f1552351c33f86bc85e3242457785ab0b0d05ee339817a815f))))) (q (q (q (ReplayFast.packedGroup 6 0xe4e25b825e871b0d7c1c642858c660a141b643919ce62cd436a8302871b010c2df831707190e1e20284090e6d097e12f8b3881372ce4065809a86df0d9c493832e8657146c19543578ee21f521aacb2f05d60bea1a5c4d107410ce6278860a866718cc4aa42858c66210a0b6c043096e0c5c0b687950ced06e66e082851b7d0676011802100c101360ce819f009906de0db81b900990c8e00c801b00c10c2659b834d05d10c0e1f38a4d04cd0a7e14f8db285d31cac4d4887283eb0d3c0fa40f181e22cd2171c47103810b562ee8eba8113022410b42af9ac60fea150c8351675071e6d581c7165d0a7e1138aa881332ccc1ad83cb01310a664938a2e85072b1c17142818ca2136c58141d38daa074a133ce6704cd071e55481c684df2aa423840b78cca02da135caab1675099e15d836e809f195c3a48562805f142c2d08a5c805700ac0658b38805700ac01781db04ce1d0c2df85b3166612fc493804f14c1099e59685b31526011a017c02f00c6113a023c5bf097e0e1c599402b8056011c227425d84061de441742258bca174c52e42198a220f82106cb4d11ca33143918d47042507e66ac8b2d068e17b422f416b82d62432058cb2f1b5611b405841ef8c660b7a0f5c8e519b1074e1f3885105d1072e23688fe838f36cc0e0c46d1379045e59780a1022d06fe26a8a88836b135459c41ad82662bb20d3c63b1d8e3b3a0d2c843138103261aa83ef08cd012606480488347175440b41619cce0aba0a8c05d075d046e1388117931a04ba089c69d120e06b206fc401166d03665988835082502ce7348302813b19f459d40758baa1592026c50f009a2ccc1e68b3480c303642d4890e80771804301849c806720d46ca867302222cbc2368dab1092211c1238f59114e22946ea803b166e01845998e5d139a0c1c517809d165a356415580dd0cca0c14158803310a61d744a78b391dde1f1c2438cc50cea0ef41a084bf00ea179459a8e751b3a27ac268829f13a636cc28889bd0ab6037c29e403380c22cbc0198b330cca091c4bf80b3166a0cfc08b803300c22ccc04e8b2d165e02cc59a89bf09ba0cfc05686651092091c2858265041e2ce4592829f0672101c0c2811304dd045e33a85e51672046c27a871c822715ac2ae40b3906a2cbc2368dd51b56365404e8cd9068e36746d989bd1ab20aac06e830500c2397473382bb00763ac43398111060e0ac42238b331092211c4e68a2f165a10647968f59077a0e6c561888b1a8e3e0c6628eef034604ec112409d848e1e72048c213162e351a030c03301a62cbc424824700c2142c1328a291116083c0e08665167202b43ce897f0da212dc26a8887165a05a40c281ff128e23542c782d1083e0d2446d40619092211c0308367139a017c59c8b3501220f2c04c4091965e00cc3328849108e018402f8b35167213440e3803b01a6091c048875d0ed602b44bf8b2d023613d40c28757128e23542468a650aee1c4c20f409180662124423806100be2cd459c89cd038e0d9c0698835048e152c59a8b2f012213cc1da4091896e2cd419f8b2f0cca13441ea83c10122165c1e480a51082058454a8b1e813312dc04e406180c229742f2803316722cd419f8b2f0cca091c268835b07aa2dac1e085970792024400f80a50eae2c7c0c2811b01a61d740fc854b02c22a54420409196d60864288817f0ab501864248847048e0ef43ce8b2c80830c841b286ae807720d412387f2806700ec04c803316662cd459c80d307d900ce01d8b2f00c2211c448803313622cdc56e89030cca2cdc0f789f1166a2ce4020840500a302b45be404193b6247a01dc03300c2211c448888b1092017c2e48a450e4d00ce04c8b33108e018444889b10002222c59c8b2f1092091c2df817100660ef44898b2d06462d4401d81a7030e0d2c0a88203166e044c028880500821d4a028c699030e044a019c09916662cd41e688351b2a01843ae8cd90212033406e867302223754182830b1cbe0ac473a89d314fe2ce41ad84d90b7e3cb442388911362222c0288eef01a62cbc23682470166008415b8033166e3ac41f383931f060a8404840b3965e2cd429883cd09b239d40b885bf1362144408b8023066a02cc18e83570bca14ec0a8825d14ba190c0e941179b2a042406680dd0ce60444182830b0562274c53f8f2d165e11b401982091d6221941f38f830725026642380611122121c25f8849139a222c51789b10132267c4898b3709fe054204cc247106a211c4248b2f01a62ce402880610eba222c44889cd145e1f5c33a85e51b2a336408480cd01ba19cc0888dd5060a0c2c2368dab1a8e045c6ce8db3137a0b0424384bf13623bbc7ac8b351cea14c426c86d501be13940198b37141624043e389d903de16b432180950501024655a863310620264140403389ca05c4048853701162c8c4d981b503960dc401940df9cea2cd420c8f2d07a61da453f84f11f0602cc72e8e671cfa2b1c1718391063e0542059c02100460bd410c40619baa20d4597846d1b2a36ac4248847198a01844e680df00ea36746d989bd034a27fc05985f703d6356c6ac81bf0fae29e4222850b0bce1da459a41bf965e33140308849108e273441a8d951baa11b46d580751b3a36cc4de81a513fe02cc2fb81eb1ab2061c06f802100a2144445288a7048e351c3f981a70612) (q (ReplayFast.packedGroup 6 0x2ccc2df867702da08d2260c0d30a12130432a450996662ce425b825e89d31cfc6ea819c89832ce459981c5030a1424404836709162cc41aa8b2d09862cd432c84b7106a16fc1d7825902ce1f9c46586850c0214b42a3448b96662ce425b8a4288bb2ccc59884b709b2032c2a28547085f09c456d419f90063b1c0cf442d82ca227c12e4429896e2ce220ec41d16662ce41ad8a10883b10742168b3a883b2ce459a8b33166e13041aa8b2d06421074332842915260cbc1b382f514c22aec1d78a35146e12fc3a280cb09aa02b4021852307161acc15340b9815a13543328b3f04e202e45b282a6885b2cdc318842c88532ccc1908310884f19941ed879881f700f45b5848b01f50e46502850d15062a92013c665066e1174013855e864f03e407d8429084e051c193431b809a2dcc73989d31d623b1c401839108260c3429d83150f7a0c6c27443e7960a0f9c21743398c920ce22a2cb33096e010c1ad8a2686eb2cdc2a283748a9f05c40ed451b965a2a4c28d81cc85fb2c1417e45178266145a1b4c56d06d1152e02e86f70fbd1516503897a869b0d3435d453d8f920dd2133cb0504ce10be18687bd0a7901364e98eb11d8e3564596842f038e06740268803088e13a42a2419f88b6067c274442f9d8e125418289d307ce111c2178545861a14f618a853a8907062c271442f9d8e1ef4217848111be3b3c45184828a773cf420c80f48a73276c7634537965a202c374453586ce02aa297c18b021d14b60a3854289d33b1c7588b370f7a10bc27484308a2f1444277881716da157a22dceb104ce200c7588b370f7a10bc22d84de84d30c5438d826880b30dcc02c44f9826a04cc5c343cf8122356459685ed079d047608e8ae288a3171c2af443799b20d1c6ac8b2d16260f3e28b883d0d590e561e78af286eb1fb422886ea855b3b1c2298a9e852b0c540d3c999034e10da0b1c4f90ef2058a137c2950729002e155800a844f0abc154401b82de007c00d8511044d070613781c106ea0ab2289c7bd0a250bf618682fc84d322541344513861a0c5407a450d81660b52241c5131549104e296899d059503d650180f5082511c64bd8a010dd5104e209853509050bf63de870b062a104c501853505f90ca654989928637000c510426994061fdc7a7870f08e209a217fc2ff149a143214fc0af053d09a6194831b04ad08ae6ca826882db2ccc0b3852f02d9089e00d801f04550886110822701210abe1a38109055d11c67a9847088133d4420443fb9ea20fea29acf5108e10aee73482ba86533d6419444139eb2104a18dcf59063510d653f843485970b2c21a4447888e10d2299ca7f0e0114c653f87028a5b0b2c381423f847e1882286c5dd1d790bfe5638ebc84d30bfc13442b582fe0ad21ecc3d91039096e12d8b34871b0e345994399801e0e62140c5e105010bfe05782fe87d30c2c22a437b860a05ec22a42a78a8a0322117c5cd07d208ba08ac11506f507e60bf8a8e8347222459d40bd83f21432057c0af012102e6597817f017202f4153417d803e006c0be81a28a4716fc25c43038606078a04ecb3b14521a9404e451f8d3e060a28dc6f50f5506de76384530f7906761f38267033a06dc55181c68a2f08fc6d94513838e200a287c93b12922982286cdb303c90f1e1e38a668a0f24bc52f450188a6266208fc019023d12362468b36823f2cbc0108757171a29ea03bc1710c6601dc08f8a9c89ff120445142ed8bb60bb227bcb2f0cca1d5a117c5670b7208ba115c02304561aaa169c5b104310ace15982d289d33b3c1918aa489cf091c244411f823e05bc320835c89c717944b0894689b7156c5e1855880c7018c0ed44cf8bca127c2bc8770899311e40fe427f84fe2cba255c953134e26fa253c8e711b2164a15ac2b50841129649383ae860706740db8aa2837339cc59a830513a60c0c4de81b88947175c101449982de15b4355448d869a1cba171cf51091909a6597849905c620f4134449983822cba048c22101211256154887689271f3c26884a486af0d5c101448d81ea1e8a1d3ceb1079101060208b32817b02f41d344838802095a23fc8611222230a12ac47f04aa164a238cf590be10e567a8839488cb2ccc49386e288c32cec5788210857b16fc15e428981960a2222fc3ad0b05089e1138ace88b73b3c0268aa4815f089c05742fd88020bf222ace73166a1bf452682b087a72ccc72e83d281eb03d438644379daa3ba221aced30e0910be7698ee8883f19cc373427984f21b82005c00b0dc1104e7c1871088133e0c22a44019f0617d21fdcf8508a90e867c285f48237239408d42ed8cc60bb21ccc01107410e4e1c98b38841b083459842e985d22cda140c6850501011e2d9804681e703cc1cc43ed886a2cc2134c23f04d107fe27a81fe83a7074c1c8423f842608fa073c56101ce0d7213bcd4704ee084c3368cc487d7230453a86a287c3021c2944287848a18cc14340af815e2b2a1eec4470e050f2e3a883ca87a7399c2308eba87971d24291820284172ce41bb820a870f0e1c59b42ed85da2dc203ac4ef0cca0cdc2b580748223002c08843c99cba2ccc59a8e730c3a17ea1e2ccc516250efe59c80cb09050836106827687771a2459c42fb95f60bea1dcca2b099d0ede010801f0032032c5c443b5880a2ce21d7ca9315910e8605684d50d15) (ReplayFast.packedGroup 6 0x19bc278892b153a0d7403b82d10702159c06189c306c2010c59c84b714160eca1b0c8631566060c59a838509ae132c1b043cb8846010c16c81710b7e076c59c8633085e12dc51482f5165e09144e58ae511a627ac04a866f086a28ba0c0c181079510d649e8504885f00940348b3880df23c403744298bca089427986750a69109e25b847e884b008400e81b886db04cc09a836c884718cc4068b39080a0d443c384d5093906de59686f715260ca41a981b6883b2b0c306437b81960d244b842e787fa2cea07bc0f7168105de201817680f7139416c807b00d5063e0b882d901da13941bd418d831e06341734407903614420adc27111ca056a1dbc4d5076e0a9a0fcc66503f10f46123897e876b0b844c841af82e20f42068c1af01a220aa1d7c45f1675012e068804a875b04d40998b490c721f6a057ccd9027602ba0ddcb35067e13445ab81bb084d0e9e172892f04e90dde5998b350c3a39cc72e8ec713a614cc21a8453074d0836106837713fa25ea017c67f02e22ccc02184b5096e00ba1c3c50b0a222dba1bdc64b04f6190c1238696805f2ccc2df8b731ada228c337831d06ce28945d686cb166a2a4c0174377841a11c21b7cb33096e080c43580390c690d2e2f18768815712fc53c80ab16650cc62498b38865f1e9c10a40ab86b602aa163ca0b058d0afe1af84fd057d02fe05f816f06b90c8643b837a86372cb436284830ae90c6659a833f099d0c0e203854885ab0d2c59c40238042008c00e863f08490b2e1e4809c82db3cb44e98ec702d90ac61f7838681af13ac06b877b0ede213c13241b3966e0c6406f417d89de05f424d81b2855b110c156871884bf0ddc47941b3809608220b6c80305060b2c186816d0a75012e1bc81b3009507c610986ad03e217aa11ec0cb1321018e16c803d00c6218211ac135007a0b644468861097a218a113c5b70086076a106c9f713f21baa0efc09103be0d1a0f9c0cb096603f20f8c3551ab1055e0ab8b0883bf33141668cd8836f12c40c5883b036d06e62df8284836f0d0c54084b081b718cc40f40bf817e036a0b3cb21167104a601e823d0f11045616c80430f09023e25c8631011d03561458139026e155444e8629022902ee598883504ca22dc1d688e0811f0edc5bf404d868e083466c4041965e2ce4598808f009a2cec4a9883500820d54596833f07de199459b893306b216f451a83db0e8a1514099845c811f023c59c402793a2009a047c4050099010659c8b2f036e013459d895303be032c59881b7009a2cec4a981f308323cf47968835027602ec59980431ce60d5459681291cbe35646ea80d501962ccc25b8b31036e013459d895303e60d545968b35152616fc05d804306de0cbc190804106621d6455d848f144a059c34f85c305a212a4359808e81ab2cdc75880d512662b841ac85bd0c7633147778a351b5619a40488745092a10dc18281e503720ac440183dd08920c341ed80f5062a069c552806105b206b20efc3ef01aa33147778b3106aa356459681b7167601344a98b3706b224cc51a8745162602440f98f2d027602ec7398b330252397c6ea8dab092a10dc18281e505620c6a0dbc04d080a2ce206ac355165a2ccc2df869f036e0bd456b40bb965e2cc40f8804d1676254c277883501aa2ccc2db804306aa2cb40ef8b37126e0d6449986670d3e28d43a2822701a62ce454684b708d60d8c5dd80bb0b2a0e3c35982e106d20824217869c844f077c5988b3301aa07c459d804d12a62cdc499869f106a10a428c8b3901772ccc2db804308d6032c33880ba83bf2ccc02181df167107c61da804c836f2cdc57081b70d2103560268b33166222f40f88b3701aa01342028b3881ab2cec41a8aab073e254c06a8665126609c4069850b015a211459c859508d60a941b4834883e301341f78b38836f1dd4414419f954a0c0c16a404d809a2cba0b6c315028b06dc0cf40ff8eb228d444240b98086032c25b82d9153a18cc4c883b303b60c740618542809b2cc41aa8b2d16722ccc11a8b3b106a03fc5998b39096e01341ad8924809b2cc4069804d1666010c11a8b3b091620d41aa8b2d167212dc59a85bf017223943ae87630eca253c04f845905ea05b439940ff8c1a032c26080b9891608d459d8b3306aa2cb459a8a930b7e39cc0268d47083a3cf47778b390252397c6ac8dd519b204ec1a3822701720d9c1b2835f05ea0ebc55d8a37146a1a7c7968cc5083208fc18282b113a602b426a866501fe2cc459d8355165a2cd41d78a93106a22dc570821108c2269c35389db13ca279c208869b00ba1bd4544844f12de081c1388135043a1cac46e89b503e21ada07fcec708c604340a285230d9a108c07f41459d6213a4223830d01ea0c540cf87bd09fe0b0a05ccb33167212dc12f409d960a144a026cb391666130472f8b31166604a46ea848b046a2cec1aa8b2d1ab22aac66c8347092a0c141588835083a02742df88bd073e09c4796867f1e7a2ce425b8eef166a39cc54989d309f60d9c17a8a6115761a7c53b8cc51626071c401814509222b6c0268b31167620d404e8419117a0e7c4738f2d155622dc31d84610f2e0a0c298830d01ea0c544cc8aa501723ac2026c0b9009913ee5998b39096e097a260c35b142108d6260865916722ccc27d8235101216140e2423596722ccc25b825e82db))) (q (ReplayFast.packedGroup 6 0xb611a87f1050d008e59c80cb012612cc59780251452142c16c8171004603b4143402580522ccc211800303062cb41aa4003965e00b459a8b39048a000c14484d9004a18cc16c817113e627ac12c807b05660ae427887690a22177c324853f01e61c52012c029166628a459c80cb166a1364016824505b200cc59b802515ba05c40e8803b0c22197c13e4033848a1fca001c02d00062cdc049824505b21472001c0330c1e000c59681870cb206f459a403380062cd45968b390ea21bec0fa4003848a2ce459888e50c6600cc01f800306a100fe01687f28067108c598869d00661b22001cb390d0a1a04016863300522ccc2118b31007e19d42f284f1166a1da432c88e5048a0b8416f800310720814268833f093e051c07d4003805a18cc0148b3308462ce401f86750bca13c459a8769048a0b8416f832316ea00640018f2d0cb20dcc20c805115162a44012846d1b2a39d472e8dd51dde36ac20f8307124636ac1708eb1166213c431d8f3d048a11b46ca8dd501b614740c080951ab221cc15589e913da037445c8b07060a351c66289d3042607c42f5819d137a02c41ee83910e2e0c340d38268800700b431980291666108c598803f0cea17942788b350ed20144012824515ba29c41dc89090a0e283c1fe82e1040a221416f81cf000600f40b88637069901460148b3308462ce433a85e50da2101427881ba807f2cc44a7841c805b00a4599842316722cc41aa8b2d165e00fc35c894f0cea1794028802916720d54211803f166200b42598b37165a1ae44a78835116e2ccc26383eb004a19d456888f910bd014659a833f09a2103420284f1037500fe211802916662ce45988355165a2cbc32c802d098e12cc59b83eb15c2009425684bb106a081445b8b3505121364018803f167200b459a8b2f09b20a2432c84bb040a142c1b9805504e2260402c82090bbe172c2028051015a11e4474405580522ccc59c802d09662cd459780310512131c59888350d3a28a42858b37004a00a4599885d02e2217c31989b713e20c942b78514807f19d42f288f90c8a11a419284f106e61da402c8349130204f422782ef092e101c2dd8563074a00ea018c405137d00b65978b3916622cd441a8205005a136430884f106e20dac02f82890e9a00c459c8b35040a00b426c8611160213c402f837304b200fc2ef85cb0756078422784bf028e0d2406a87fa807f2cc445f8b3506e60a241b584d90ed2015402c8349074a028409640318d3a09c408b80590a220ea447780a70f9d00b659a820500be00b459a833f08462ce45988355165a00a459984f100021ae44a786750bca20d456880d9040a0154597402d965e196459c8b31106a0d5459688850452081459a806908462ce45988355165a00a459984f1106a221411480d90d72253c33a8a8b1522179456882e111ca23743b185f3040a22dc59a803116622cd4457802d00ca0cfc12d403180b222a401b803f069e0dac19d8943006101a620284d1067e1034198405f8c0e18243da4055966a2cc42ac8185007e0164457802d00ca096a01fc2e1115200dc3a682e1115200dc1a78807040500c62ac8b370316009417980bb0602281c0a1402985b22cc40148247106a2cbc018803f00aa2cc421180291586211c424805f0eb22cb40758746807f18cc16f802109e206e2018c423007e015459c8b3100522b0c423884900be1d645968b2f156a20d4562824705b212dc32c8187052201a439c8a5d09e2297c2f2874b097e18cc117860501f215a40368031071e0e2c0e283250a4e13b413e81e913922bac0358477089a094a035c65916ce2b7c167848f0c4d01a602a8b31084600a456188471092017c3ac8747165900c60188b2c80ab2ce459a835b166200a4597884710922b0c41a824705b2108c3198ae500aa209404c806b01562c2c1ea4055966200a45978835048e0b643a3851d00ee2cb2014cb3900d201540148ae1004a0d5459682051672108c020851f02ae0e2202ac4c3166900a616c8b39084612dc598863300521d1c03988c50912224c44580c309860a042788b3501d61ce42e485bf017e109407c814d177a02142118b3100e600a43a384890eba130c59a85bf0c6603ac4628893018613c405f836d120e09c4006800f00220152042c08516722cc4211807300521d1c244875d09862cd407584f1120e09c446288930c6605a4082835c810b021418b835f057e248450c86a916b20b142b48122810b0214101414d96722cc403980290e8e18cc462889301860d42042c08507c103e6340862e80e72ce403984b7013501ce59c842300521d1c16c836716a6032c1af836509e20ccc55b8633096e01cc07c801d100208bc2138087029e05344358169098a0d740aa8adf06a103e627883330c6612dc142888106fe05a407c808710d5030e59c84b70c32092c1684029840a13c421180c3010e02340148b390c660b6425b84c3166a03ac19982db146a28dc57e8b3d110205a4435809a85b72cb459c84b705ea026a168c2490c2627d2102c0cb1671030e16c851d048a2cba014c2d901862cb41e585bf02e2036c16c84b5167210bc168836510d60bd4014891704522acc51a832510c602e43c0820485a32cb403b8b2e818714745504077884602341e5804305b205c42df81db16720b6c3198069085e12dc1228ae50566) (q (ReplayFast.packedGroup 6 0xaa409d823f060a2ce40658b2d008210647778a6b1e5a3cf41508b3703d23ac408682fd1cba129c25b894b129a1b7c34e8201012a0212086c4191e5a3cf4763816d05fa0b0c24088df114503de5988355165a0a8445b806f166e0a5c02081e9166a2a4c48e80db03460ec40c982f3033a1892077cb3106aa2cb4473819080e701cc59c80cb14360de41058405156e03da039c07312a62ce426a849d099a2cba076c10d015a2de426a8b3106aa2cb40208b350a960d0c1a9822d0412056c08987230d8e03bc09440bf86aa2cb45498b3104a22cbc4c981c50cca02b413881d680e72a3403940bd9baa0d5405e40a186aa2cb43e480be80e72ce40398b3501422cbc05680cb0416010459881b506aa2cb426686d116360fd43bc80d109760174549809903e2073427785b304e2169c1d6812a81872cc41aa8b2d152607c453181cc814301bc59b80731d8e3cf472e8eef0276028426f808f80de2cdc59882a11d62375459a80410c3a0d546ac8b2d1ce60264026893306b205a40348f2d110a331420c80831b56125437e8437060a2c140f2830d1006116c04740a1966a01bc0398041166e2cc40508355165a06843778983152624cc1ac806914aa1ecc15186a103861b0a050cb37052e2cc415089de80e701cc05040bf966e0d54596804106ea28240c440a1808201bc59b829703022cd41a98b3106aa2cb454989270f52064c0de862480e701bc59b829716620a841aa8b2d00822cd4108846100aa2a4c49381e9017e22dc1d8819300e606744ea89d70d6101be1df8b3500820d545968a93124e030c59a804106aa2cb40378b3101322a4c02382a10142241c34e854d05c22ce4259871f0c7e1cb2061c59d1575028605080cb167102861aa806f16622cb44728b2f11ce09c459a8a930082026402384b9054222dc49380ed001e29840f48a6b167226e448e846104220ebc1d88a1713ce1042047caa5062a2a7c001406f966a01041aa8b2d16720fe408b84f1094a0e2425f863109422cbc0618247011e2cd41aa8b2d022e2cc402084f1026212943188b3907f22cbc0618247124e1d643428681001e12cc472866d0be6027c2a6806f006e0c9a047c0cb09f2023c13880a101962d92050cb7f01420a92047c63109f22ce406584b316621a7448388af011d04c659c84f10169045e59c8689077d03ce0f18b2e81db293c59c40038e1604c404c80031e5a09ba06fcb2f1b56072a055c7b1042901be1aa8b2d166a239435c8763021e072410387730155003e597800f166e13c4055800f1541013659882a106aa0d1c026826b19b1003e10f8b3701260b640078171167212cc0d980df063e2cbc2ab88fd09ca032c076400f966e087c0a48b3901be0c7c59c876d096600dc008800f041e003416c80931662045c0378217166a204c07981a9165a050c13f406f85b2024c03740f3966212243af80f2843f2ce41f78b36835306a410f4149966e05241f78b3882930524599410d815a135408642159baa26f2102c589066a157a0f7c24503dd07d63b883da831b090413184e70f2a2772067c2b704f501ae16e84ef08a10196032806b0d2d02060678080826b04d428b41898a7a2cda0bcc18902f206320f8c329165907a650483ea8287010428f8b3a809b0d5402640038006050c204419f833e2cba0edca930631073e2e9842881ff03fc59d41c586aa146c59d41bd86120102068c37901a106ee201825e83730a7c1e7419d85d201020c8cb3f16750606398804082d31a7c59d415f90be01020abc2f1008102a60548b3a822b2ccc08a831082ab356459685ed0455000e12b840100060e82014c0291675054e0a98b3a829f121c59d414d874e2cea0a1c00307f504b62558b3a82470a6459d411987da2cea08bcb81167503ae0758b3a820b000c25740fb97362cea07cc9a1167503de001843281e72dec59d40e380062e0a06dc6a7167503665078b3a81af038c59d40d590662cea061c003161d02fe4cf8b3a8177000c47b40b985ca2cea05ac00304c102ae00183f2813310ec59d4085936e2cea03dc94f167501de4458b3a80e71eac59d406d8006187a035caf1167501a651a8b3a80cb2b4c59d4063935a2cea02fcad91675015657b8b3a80a3212459d404993562cea01fca29167500ee51b8b3a8067211c59d402d924e2a4c1cd8389157600b425f8171017100b659d8029896e249c5498183088a0e5c5308abb097e0b6402181710856076c0a980cb13222cf41d982bd0a22082432186390c7a150411980b502ae0df444e839d02be0a72012c025048e25fc59786d109aa20d44248847139a00a419f8b2f0da2032c05683710f9e1dc40c2852102d207fc38e855d09c613dc0c882ef10fe089413a8511148e0994144899700c500a60148265041e212442389a1106a0cfc36884d5048e2ac455f802d0bca2a4c18c8b6b13d61442016c265146a1b443b889cd019613540568a61097e27ac0b8802d051208544cb850f046900b61048511070e15040c2829b01ed00a64e6833f077a2974112831916d627ac288402596762cbc00188f68047100c26a829b06de0122001c023166e108c0128633165e2acc560850b00522ccc00189271672032c1aa8b2d1526106c02389510fde0b640b8892b023200b4012850b00522ccc0118b3700062a4c023892b15662b044938a0b01ad) (ReplayFast.packedGroup 6 0xd1c0028cc4803f015c0934017965a356415781eb03bd004e1aa8041088a2cb2003c0070026005c1228b2e8027001c0048b3904b2004c1aa8b2d00120122009cb2f0032028c09984dd02f221bc065801305de11d423e84070671005e0468858800f001c1238030800f2cbc00f8b39002e007c003804d165a0d5200bcb33008212dc4f580bf011a0b6459c8b33071a005c0c687470c1a2cb2026c92701fe00ec0c1401f803e135459c401f826619940528007045a008400f808d05b20adc09f8b3906f6032c4378179165a25bc13882ef1526017448384b1039a06b401b86d1161203f40c58771166612ec2be8a4706a614ac3fd8342800f008400c8b35067e001c123804d011a0b640b882c916721344027850b00d200ec59780a5016e199405a82b7165a18f444281790266032c09f8649054a0a4c2ac404f811a003c2c68667165e02d43218a510d2a01b2026cb39009a003c14b8041000e091c59a84d101962cbc052846f009e247434a80c3042216f40b48adb02f2276c099829305de21cc3fd8095148e21d2027cb35009a2cbc05280cb09a20d545968007048e0cfc0078b21163e254c23a807d00f224cc1ac85bd00d205a44428a3110ea24e40bc8097097620fa026c665165d001e0038665165d001e59a804f1dde2ce401d8069000e00c473a8f2d029612040078b2f1b56029405b89eb08de2cb46ac8085009a02a40b480cb1baa22147588495198a046c1828cd9017a064434e81ed0266074c6a382e1155a0f7472e830d100614ec0cf829480db254c590404f8062003c59789eb052e24cc34a895302cd00c615089eb165d001e0038b3300860b6459c84b70479005e069875d1611001e59c8a71001e005c0038b35094a2cb40474017807e24c42838a2301ae249c4968b3505ce0cfc26882b10d2a268a003c007145a00c4515850b0cae29c400b8031000e28ac516804f048e01b4442878a80db003c2688031043a001c19f8a2d145624241238249110a1f3c1a28b2d0bc6016c07883c3130a0e0408389590135013e2028104802f242c2f2860b002e091c292806c802f22140478b2c8027101432b833f09a2119a003c089019604cc05184050cae00c4007890914e22df423a847d00fe01e4261800700261d4404082d9002e0b1c1e34007867e032c26a8a71165a05cc5a781d104362994585826d0af2017409083c1018e013c003814105ae2b7a044cb35094a2cb417d4007965a195c02787490282251c56f818b000e08e4362403189aa032c09980a30e122cb4538800f165e033c16c84050196028c09982a5165e0bbc26a813d0cca038c0048089006203145be815708ea11f403c8875049e12ec3a4886d0c92159c30540e3965e008400c81ee819f00fc4988099029e141c4dd812d1669022604480088187003c48e8355054224cc3498b2d0be62e12040c34f0102080a05fc04105b20234599804302e22264065810281770a0c20940b582e20b644b588d2813f0234067408996720fe4044824d01c5023e59782450cba047a024c049167202ec597404996621ae43b180410eca2f8c00782a1052e01ec312869d0cea2cbc024885b115a1efc19f848280e7111c4ce83dc80df2ce405d8b2e80c7084c0728cc480533b1c59a828f05fe3b3c156400980e600a44e7807316620a8404f80290b2a3bbc0048b39019612dc59780ad026a1df42a340099cba2cc4020806f166e07a403980290b2a2cd41aa8b2d15263cf400480b51d8e0a8445b809f0276023c03980290b2a168c0208b35124e0d545968a9309de02d459882a100de2cdc4a9804900c6290c59c8b79090a02fc59786650f360da41a080ec811f06d459c86830d0e032c59780ad026a05e422782a504aa017413881cd011d002601484ef016a3b1c59882a1013e04ec0398355165a010459a8009152e239c07789070d3a15341708eef01ee199c0fd8b2f1e7a02b42d1859516720da409a868309aa08ec061844f155a017472e83a3011e254c0fb40f781de0d5459a806f166e2cc459688e700522a5c05a89370d9e254c2708b2f163210b205ac06f166e0a5c598821113b606744f389e5123a0d54596804116d2189204fcb3100e6010459a802907760a841aa8b2d11ca064404f84ef124e168c2ca8a41021e288c0db8129031608b440b40a99baa0c1c0548e5c80ab2cdc14b8b311baa247410884610302015405081c68107059458d801104b900a61aa8b3516622cb40208a93124e19d401488e50d72043c3b187650392081c0ea8791104100a61aa8d5900822cb459a839b1a8e043466289271526298453584a51e5a01bc05a82a91d62375430e8e7319b2020c09d823f0dfa0c1408880f71e7a2ce47778ec70832044c1618b7516e6288401482ca82270d545968b350082129408889271526298453580f71dde2ce46ea839b1a8e04ec0868cc51ab202d41548cd9047e0c1430e8e7301061bf40b6802d1cb9044659780bb167104360208b3506aa2cb4549867502d22ce405d8b2e816b0d546ac8b2d04420abc6628cd907e209da039c073167213c405a408586aa3564088407396620d54596807300822cd44938a9300de3ac46ea861d1ab239cc15084450eb2050c04c804d14c2351c01d8cc5055229ac59c80ff19b2020c09d86fd047e0c1407b808500520f22042cec71baa0d546ac8b31009a)))) (q (q (ReplayFast.packedGroup 6 0x1140048b2f1ab22cb403f8091000a2b3c662809f0f921fb4321848c800b2cc4002802480a700240864005802e0012022c009021a2cda01cc0251662033c4264023965e2ce459880250da2008c47280390bae011459c85a301962112022c1ff020e0974107801f01a900e65978b391662008c47286650da20d8c25b84ef0b62045416680cb108a16542d1836903fe041c01c82d90ced008e546858b0b2a168c2ce8023165e009459c8b31151a16742d18595096e290c20180ad01962a4c33286d1013203dc0ff810704ba0da409a80390362233c10482a510c201dc1da82230f99008e59c8b2f151a1a0c05684d502f2223c25b8a430cca1b441b181ff07be0da4011808d0ade04fc23e84390f6e01aa018cd950013003c0044027801e39ca012cb35001f2cc459c8b2f008a003c3688027165a001c19f86650062142c5e184f50f9e00940ed878f0cea0c6c15a8544804b003c0138b2d0c1a2cbc0228027004a2cb2018cb39165e003c368833f00620d9c3e7871d044a01ec029403196722cbc022800f004e2cb4003866506e61514268833f11ca00c42f2867500f6014e5978045004e2cb4007860d004900c6018852f09b50126597863f012605bc56688cd048e0e7a020cb2f06461264030403382ee2ce2013c0b7165d007e02886e480272cbc12e817104862be2007cb2f008a2ce4597800f1d62022c047400f96722cbc01382710196003c36881010ee1003e597800f0cca0dca007cb39165e001c144800f01b21364104806106963564029809b0cce016c59c8b2f1dde007c66280af19b204240138007001e00cc144820906962cb41c180610ed235640298dd5060a036404d866701020a3413c80a9008236ac1e288e70bca0cd4138840b1e5a3cf4065813b00260874053830301de0494069805503020b046a38e7501421b540f18a050175004e59c8b2f004e001c0078033051208241a58b2d11ce1da42f28d5900b201842888f2d01b2007c6628041013607a433387fb030a1f3c59c8b2f1dde02bc66c810907063754182800f01020a3413c80a9008236ac46f813b00920b040368d47002603bc73a8a310daa02d40ce406d9672375400780810082237c0368eef001e14e410680eb01e60aea036c8730e560214107820308060c4c3a7405b965e2ce405682a680a72cbc00f8cc519b204ec6d583c5037202bc08483831b2a01b423683d905f2014c6ea89fe80a73bbc5978b3919b2042400f8cc5015e0a3413c802707060c2c1608271000e0a24007803308163cb479e80cb057602ec3328a8f020202cc0c281071cb9009e59c8b2f000e0a2400780330a22007c16c80271d620fdc31f809303e604dc09c8095034a12fc02d836706e20784102855700a5016e59c8b2f0512069426c80cb1622112c20a841702b216bc104876901f21922013cb2f167211b40038cd9003e331409d8dd5016e1b4402d8b39165e001c0078665015a01e434e80d9003e136414480a3013616f41b983b70412057c4ed802680b736540aa805b165e2ce4777801f198a02bc66c8109051a05ec43b83050582001c0078033016e2cb433282890a22102c7968f3d0276142c27a87cf1b56076c40e86751666397c1e689ff01b5016e0b88b39165e13640568179016e2cb4332833f05121444065849f0abe1fec1b985df0b96062c104815100b606fc14583e50526131205ac53901d5025659c8b2f1d62007c045876d0ee1023e59c8b2f09b2032c14480ad067e199416a80c906e207d203ccb2f004a2b9c596401f965e007c13882eb165a01e44838025965e2ce4003866507a200942a24079808a2cba02dcb3909b212b4239839480672ce459780d9011e00fc332824700a200cc1e881d116722cbc1448209066a136402d8b2f167200fc14480c3077a2ccc25b832d12fa01e4585405b965a016c2f1818702160f0a02ccb2f039e1da200fcb39165e032c26c810f001e036404a801f015a2cba00fc01f025e038405a863d0c720164368877080b32ce459780cb130213641448179025e03a407081390c9201643b4866701d9025604a806f02d1043e0228b2e821b06bc5974107965e1b442514105965e193c26440db82c202cc05dc00f050602ec552830d009a0c5406d41038336066403483bc812f06540cb809681ff0f8c26f80ea81fb0b642d9854e81f706ec59c404b80962ce207cc64d03f9012e02581dc81ef008400e831d05a503d62ab847b010e058c101406580de0192054c06f015100ee037803a80d301bc034400380de000a02ac06f00a903c60378152813301bc04c40d580de0352077c06f029903b6037818e813b01bc04e40eb80de0f9a072c06f02d9038e037826681b701bc07a40d980de04b206bc06f05c5034e0378460819f01bc08c40c780de03aa062c06f01f5030e03780f8817f01bc06d40bd80de036205cc06f137502ae0378694814701bc0c8409b80de24da04bc06f01710256037893280f701bc03d407780de01da047c06f0e6d022603782e6810b01bc5c2408180de0a5a02fc06f00bd0146037805080ff01bc48e403f80de00fa03ec06f126100ce019806e80f312fc5aa838e80db36545978dab08da02aa02bc9950f4a246a027c2d90b6e010c3bc897902d60822026c1a70a022cda024cdab017900c62b1898f023a0f02002cd4705ee35645968091159e) (q (ReplayFast.packedGroup 5 0x420c8f3d000e014c7588dd51e5a0d546ac8005055621dc1908305002a003c59c8031004e01147778b31004a375400083551ab20aac003800510ee0c145968a93008e0c8405f810308323cf40298eb100fe3cb425b80430026397c4e9801700622cc4000800706aa00146ea80df001e00c401280271dde2cbc598817100020d545968a93008e03c42858dd51ab20aac0038877060a004c72f89d30642106479e80531d623cb440180bb0cca0c8c0308041057a08c41b483db0c7218f41eb817508ae030200bc75905ea24d406f8635011202e4401806500be02ec3cb8e8b0082236440c895d0d8d00565998e5d0c3a274c05d88030062375406f401396720094598804500020d545968a93008e040c029807f0712060c04b802d0356282c5358a750a1621340448729120e2cac062400d96722cc40128355165a2a4c023817105b2001c01788a301e2060a000c00f1672002459780531d62005c00c82d902e2059400083d3096e03dc0218013001e014c758801700020f4c006831701f500360078b39165e014c7588017003205943ca800107a603dc0068015001e01145988b2f1672006403f80531d62005c0b2800107a603dc3ca800d04061de40d8851109de05c416c82dd00a2033c02780e7075a2ab200ac665165e2ce40b28779040606c410787db0412021432183d10155004e1138013165e2ce40b285b3002a0c5c18780670431004e3ca825d0026021c3e584e4801b2ce40048b2f096e0b64006808701ea14a2000c025004e003c0188eef008a2cbc59c80531d62005c02a80191baa35641558877060a3cb419081d300e60c3459681650b6605c416c8a93009a0c5401a86d10cca00cc01b80251672011401880330cfe375400085d7071a06ec53c89270f720c94207803b003e0f1405840378ef2080c068803700ba079c40786c70f4a1b0a01ac0451dde003c59c8f2d1e7a106450180d70fee255c065828f01ee00d200fcb3111ca007c1974033965e2ce4266866501961b440b284ef0b6605c416c82dd04ba00cc19e840307b627bc104803d110603f42d1859b046e2b5426987b6806b2cbc59c836309de199442285a30b2a07fc1b48107006a082200cc13316722cc4012800f045a006402a8b2d00b201c421e8441087e11f423a8a930196016c4f18a1d0dee23942be81d880b72ce459784ef05ba05e4065888f0b8e101c2af4059965e0adc0528afe80ab2ce459782dd02ba13bc0c385d50da20bb403a86650196140c47688eb06ae012c2208457028e05f42728afe802f0bec0188b311baa015400b80de80ab2ce459780310da2014c6ea8d47022a0b640b882f701be) (ReplayFast.packedGroup 4 0x594019825d014a004426a87ae800b040c0028063017900160048b2f008a003c777802700622cc40128d590016001c0018d47165a2a4c00081f10dee15d415a8815000a0fa46ea810d1d62106479e8ec71e5a02740e980de800f000c6a38dd5000a0c12001c0311ab20aac0018dd51155000e6ea800f16622cbc0228025004e3bbc00480311ab2002c5968a9300023b1c796827308aa000c01183ff1cbe274c00381f10dee23942ba8537003603fc0868eb0800f00c40078027008a2cc47778025165e00245968a930002000c01183ff1cbe001c6ac800b04e611543328ec71e5a015c009803119b20d1c06f401381ca0c8c030843103f2038c0248eb08007003c777802500623564005827308aa106479e8b2d00023cb45998377061a000c01280271cba274c599861d0002004c007804500620094598800108ca356476380150012043200aceb107921ef426f80df03e23364157401390060a0c0a24003862a000c0098015004a2cc45968a93119e01a43bb86f711ca01ec04485750fb222d200accd9068e037a009c0271dde003c00480011cba3b1c401802900260114018802516622cb45498b33119e01a401d84650cfe356426f80b103e200e41e24013912a3b3c1e9810d1d61001601882f7019a0372000cb310062003c0128eef004e))) (q (ReplayFast.packedGroup 3 0x1eec26a80ad150e23a402e82710ff1001600280070002009404c8b2c800f00145968023166500165978503165e19945978b3903ba012c272815d0f2a2ce40008b2f00120e640be81870baa13bc046832b073a149426288cd1729000e000807d008900061aa8031001e2cbc59c8d59055600043688f3d0832000c6a38007000a336426a80ad068e1cfc6ea832100162ce40228025165e0014001817105b213540158b2d1526237c2188a2109ca1bbc0bf842103f21b1a005c08300123bbc0868eb100023b1c796809d0012003c0138031021a3ac41e481d3001a0702002c025165a000c6a38005165e2ce400180010da2) (q (ReplayFast.packedGroup 2 0x140818024800f00140038759004900060028001004a01bc091400d800a009425280008007001c001400980121d1a005c935004900260028001018e0092001c00301722cc2003c03f000100162778b2f000a28fc0128b31165e2ce400281050042007416e80cb0cca144419b855f0aba1e7c2f285d10316) (ReplayFast.packedGroup 0 0x40068007000a2ccc1b3800b0006254c1c9400180022cb40048b32800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000040040000000000000000a00080000004202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000040040000000000000000a00080000004202000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000040040000000000000000a00080000004202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 58, 87, 101, 103, 170, 182, 218, 230, 235, 250] 0x4000840040000000040040000000000000000a00080000004202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
