import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x145e84286)) (leaf 0x15629c51883)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2bb)) (leaf 0x1822e45a899)) (.fork (leaf 0xda19431845) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c8e8)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742d855) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1546a128e)) (leaf 0x1722c454889)) (.fork (leaf 0xf21642b855) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1776e72a2)) (leaf 0x1722d452895)) (.fork (leaf 0x1021842e851) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 42 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 46 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c691520)) (leaf 0x10f1a5)) (.fork (leaf 0xae14c23817) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1d432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x16c6d129c)) (leaf 0x1762d459833)) (.fork (leaf 0xc217c2d81f) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043f87d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15deb4294)) (leaf 0x1622b45588d)) (.fork (leaf 0x1b61742d84b) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e43b869) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x184f022aa)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe61ac33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 44 5 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x148e8a512)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xbe1642b817) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec39863) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1686c929a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xba1542681d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1498e2)) (leaf 0x1d62b45588b)) (.fork (leaf 0xc21642a849) (leaf 0x5a034))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xce19431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d639471863)) (.fork (leaf 0x15626c45883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 43 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14fe9828c)) (leaf 0x1111a7)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1508f0)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1181df)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c4b81f) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x160eba296)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf616c2581b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32462845)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1578fe)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3a472865)) (.fork (leaf 0x10e18d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b635469853)) (.fork (leaf 0x1021c436831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 50 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x144858)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1181d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1d432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1656c3584)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1111c7)) (.fork (leaf 0x1d61b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x156ea6290)) (leaf 0x1762b4558a3)) (.fork (leaf 0xc21642b819) (leaf 0x87))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x118a2f)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce39471863)) (.fork (leaf 0x13623445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 47 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14d693524)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xee15c23817) (leaf 0x10ea1b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de39c53867)) (.fork (leaf 0x1a626c49883) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16f6d729e)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2b84f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1101df)) (.fork (leaf 0x2022043e841) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023c4778ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15eeb6294)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1568fc)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c31843) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d2394718c5)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437869) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 44 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x149e8c516)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3a473867)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1696cb594)) (leaf 0x16e2d459833)) (.fork (leaf 0x10315d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15b6af292)) (leaf 0x3542e8570ac1562884502a)) (.fork (leaf 0x1b21642a849) (leaf 0x79072))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16e27c4b817) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619431823) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 43 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1478de)) (leaf 0x1d22a453889)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d439855) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1a433827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x151872)) (leaf 0x1ea2d459895)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023846f8a1)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x161ebc576)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2b3)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239452865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1d439833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x146685286)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1e61d439833) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2bf)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea19431845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11018f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x164ec2582)) (leaf 0x1e22c456891)) (.fork (leaf 0xba16c2681d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61cc3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1488e0)) (leaf 0x1d22e454889)) (.fork (leaf 0x1b21642b855) (leaf 0x85))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc33857) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c31827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e195) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x152874)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1021842c851) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 42 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14ce92522)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1ae15c29817) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x14f86e)) (leaf 0x1e62d459893)) (.fork (leaf 0xc217c2b81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x121892))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15e6b5294)) (leaf 0x1da2b4558a5)) (.fork (leaf 0x1b61742d81b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x185703604)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844f891) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14968b514)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xee1642b847) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d434865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x168eca592)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43685d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d895) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x15a6ad292)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1b21842c855) (leaf 0x72064))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x154878)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe61ac32863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 43 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 48 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x150e9a28c)) (leaf 0x1622a453889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32855) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1a433863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1736df2a0)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xbe15c2781f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023846f8d9)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2844f88f) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1616bb574)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b616c2581b) (leaf 0x19222424809))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x18c7112ae)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x103163) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2444788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12681c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e821) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 45 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x148689288)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xb215c29817) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61dc39833) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11718f) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x165ec4586)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xc21742a81d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43d85d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x157ea8290)) (leaf 0x1762b45588b)) (.fork (leaf 0xf21642b819) (leaf 0x5602c))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33857) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x153876)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe619c32863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 51 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 47 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1468dc)) (leaf 0x1ce2dc53827)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2644a893) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1706d929e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1141df)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14b866)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b61ec2d853) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14be9028a)) (leaf 0x1ca2d452825)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc29833) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c63867)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x14e8ec)) (leaf 0x1762d459893)) (.fork (leaf 0x10815d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14a8e4)) (leaf 0x1121ab)) (.fork (leaf 0x1b21e42c855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15587a)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xe619431843) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 44 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15369f28e)) (leaf 0x1722a452889)) (.fork (leaf 0xc21642b855) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d432855) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x176ee62a2)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfe17c2781f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023846c8d1)) (.fork (leaf 0x15224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3346284d)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f81f) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1626bd578)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc21742d81d) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2b7)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15629451883) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 46 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x145e84506)) (leaf 0x1c62ac51883)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2bd)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x164ec2298)) (leaf 0x1822c456831)) (.fork (leaf 0xba16c2a81d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x148860)) (leaf 0x1d22c454889)) (.fork (leaf 0xb215c2a819) (leaf 0x5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39857) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23a473869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1776e75cc)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1021842e821) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 42 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14ce9228a)) (leaf 0x1111a5)) (.fork (leaf 0xee15c29817) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x109145) (leaf 0x1ee3bc73867)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x16ced229c)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc217c2b84f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x2022043f879) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10d1ef)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15deb4566)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1857032aa)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 44 6 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 49 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14968b288)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3a473867)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x168eca29a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xfa1742a81d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3184b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x159eac292)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xc21642a819) (leaf 0x6704e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e6f52a6)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1c619c32863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 48 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15069928c)) (leaf 0x15229c52889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1d439855) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd219c31827) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x172ede2a0)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846f8dd)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43282d) (leaf 0x122894))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c4688b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1616bb296)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda13425845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10f18d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c434851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227448821) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 45 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1448d8)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235469855)) (.fork (leaf 0xee1cc31833) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xca18c22825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c718a7)) (.fork (leaf 0x11518f) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x165ec4298)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0xc21742a84d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19231c62889)) (.fork (leaf 0xf61b43584b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1576a7290)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xf21642b849) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17aeee2a4)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd619c32863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15623445883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 51 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 57 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14685c)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x110a1f))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822f45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x16fed829e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfe17c2d857) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1121df)) (.fork (leaf 0x2022043c871) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xce595242))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15eeb656a)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b616c2984b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1887092ac)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c31823) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2744680d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14585a)) (leaf 0x16a2b452825)) (.fork (leaf 0xee1642b817) (leaf 0x112a23))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14e86c)) (leaf 0x1762d4598a3)) (.fork (leaf 0x10615d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2544681d) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14a864)) (leaf 0x10f1ab)) (.fork (leaf 0xf21642a819) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3b47586b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x181efc2a8)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1c61ac32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234466851)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x152e9e28e)) (leaf 0x1622a452889)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d432855) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1518f2)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023846e8d9)) (.fork (leaf 0x13224444809) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17e2844f81f) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1626bd296)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21742d855) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2b5)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd219431825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10e1a1) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 46 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x146685508)) (leaf 0x15a2a4528a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1111d3)) (.fork (leaf 0xf61dc39863) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x63e)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xea19431825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11218f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1656c3298)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1566a5290)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xc21642b849) (leaf 0x7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc2b837) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xce18c23827) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23a473869)) (.fork (leaf 0x117195) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1528f4)) (leaf 0x1ea2d452895)) (.fork (leaf 0x10218428821) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ce394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1e638c69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 42 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(finish h)⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 47 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14d69328a)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14f8ee)) (leaf 0x1762dc598a3)) (.fork (leaf 0xc217c2781f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043f841) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1161ef)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15e6b5568)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434859) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x15687c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 44 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 49 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149e8c288)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xb215c23817) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1696cb29a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f42e83d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x120890))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744d88d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15aeae292)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xf21642a849) (leaf 0x73066))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1548f8)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xd619431843) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2444688b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e899) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 48 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14785e)) (leaf 0x1722a453889)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a25449815) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x173ee02a0)) (leaf 0x17a2d459895)) (.fork (leaf 0x1be17c2b84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846f8d1)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1942682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4781f) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x161ebc296)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x18ff1862e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10c163) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d2394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1d439863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844e821) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x148e8a288)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xee17c2c857) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc31833) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d86a)) (leaf 0x10e1b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021f43d83d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x149862)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1b21642b819) (leaf 0x5702e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xce19431843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 43 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 52 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f69728c)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x150870)) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2844f897) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14b8e6)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1b616c2981b) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15787e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 45 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c69128a)) (leaf 0x348390560a814a28842024)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x16bed029c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x10c15d) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3584b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15d6b3294)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6989b)) (.fork (leaf 0x106a0b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x111197) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1558fa)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xe619431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 44 5 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x153ea028e)) (leaf 0x1d22a452889)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x176ee65ca)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x10aa13) (leaf 0x20230440841))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a3144684d)) (.fork (leaf 0x10a16d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4d897) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14c868)) (leaf 0x1622b454831)) (.fork (leaf 0xba16c2a84d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2b9)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1b432863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 46 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4c1e8821e87df0e9c1d6822287d743dc8834305860a3d621f3c3051ead0f961828f5487c30c147a943db860a3d4213cc2791cd90f6613c8e6a879f09e473443cb84f2399a1cbc2791cc90a361468e5e872b0a3472e4393851a396a1c8c28d1cb10e3e1468e56859f0b3c720438d859e38fa1c5c2cf1c790e261678e3a870f0b3c71c4383801638c21c0c2e71bb50df61738dd886f30b9c6eb437785ce37521b8c2871b710b461688da886bf0b446d342d385a6366a178c2d31b310a0e6c582f1050635f21aec2f11af10d666248986869b3124417434b988a1d0a1a4cc490e010d1e62486fe868b312437e434398921bea1a0cc450ddd0cfe05c833d896a051219dc78f12290ce61ec821e864b314c2e68323866e0e62190c7e50fce319218fc96f16762c0a187c22f0e6a27bc39543099ed63db4183c33918a50c167a680011e9d0c0e47a88f711f223ec11289d913ba3192180c231189d0bfe62782fd80da314a17dc095011d0be65718ae504410bde626887519de21ca17acdb11b660b663a08c50859f38d412c8e36851b394c72a81ad989e06b2142ce431942391213fce6f1ce209ee0f18c4e84f339841318e628267388470f8df5193637da097c1331c15002e0058e1b1c1609dc00582e105ce386c0978dcb1bb637b400582e7050e386c0978e1d1c0638146fa8df71bd2376417a8dc884ef377c64b8de0825f382c6e08c8b1b85002e17b812f05ce37741708dcf05b236fc1688daf04f609e413f8285051a09dc0059105220634fa005c00b1a9909de13b8d5a851b0a346b24285850a35ca13fc27f1b0509e613c8d9284f70b3c6d0412f85ce0b8414382d105a637c46f98ddf1bc2376c6e58dcd1b8236ec6d48d9b05f20a0c13d8d7b1afa35dc6b5812f1ad10be66c5813b1b090bde17382e1050e381c7048df51bee0bcc6f68ddb1b9a0bd66dc8db1190a36ca179cdf71bea377c6498de085e30bc46b382291ad10bc613d8d6a85cf374412d8dd285c30a1c16c8dbc850f0b841738287050609ec6c68d8f1b0e35ec6be8d771ad604846b442e785a63672170c2d11b550b6616c82d3059e367a16cc2d11b590b4e6ca80031b2d0b466d1822f1b490b3e13c82871b2109e613f82791b0109fe142827f1ae10a1614682851ac50a3614682cf2206440469e42cf8016352a146c2771ab10a1e13c82831afd09e613f82791add09fe142827f1ac10a161428287220243fc69d428780163522142c2771aad0a0e13c827b1ad909e613f82791abd09fe13f828321fe43f469c42838016351a13fc2771aa909ee13c8d5d04f609fc87d90f91a6909fe0058d4284f709dc6a8427984f209ec87e90fb1a6d09ee0058d4484f3354c13bcc471a9d002e6218d4080130024676800a84eb0024675800a84e70024674800a84df0024673800a84db002466d800a800f002465f800a800b001463a800684c70014639800684b70014638800680070014637800680030004636800284b300046358002845f00046348002845300046338002844b31246228c608447311c6218c5e844331146248c5c843f310c6238c5a843b002c62080088413002c61d8008840f30dc0054205986a002a101cc3300150806612800a83f3308c00541f5983e002a0f9cbaf001507c65d6800a83df2eac00541ed957a002a0f5cab90015074e55b800a83a32ad400541c59332001a0e1c997000d07064ca8006837f264400341bd931a001a0ddc98b000d06e64ad8002836f255400141b59296002a0d9c845000d06c64218006835f210400341a5907e001a0cfc83d000d066e41d8006833320e40034197906e001a0c9c76f000d06463b5800683171da400341878ece001a0c2c765000d060e3b0800683031ca4001417f8e4a000a0bec721000d05ee38f800682f31c7400341778e36001a0bac719000d059e38b800682cb1c5400341638e26001a0aec711000d04fe387800682731b3c00141358d9a000a097c6c9000504863638002823f001c3618004823b001c36080048237001c35f80048233001c35e8004822f000c35c8000822b000c35b8000821f000c35a8000821b000c3598000820b000c35880008207000c357800082030024355800a81fb0024353800a81f70024352800a81f30024351800a81cb0024350800a819b1a3c00440cb8cce0022064c5f30011031e2f78008818b0d3400240c386960012060c349000902fe1a38004817b0d1400240ad86860012054c3410009029619f800481470cf400240a18676001204fc307000102761828000812f0c04000408d85fa0002045c2f7001102261798008810f070c0024083837e0012040c1bd000901fe0dd800480fb06e4002407b836e001203cc183000101de0c0800080eb05fc000407382fa0002038c0cd00090186065800480b3031400240578186001202ac0c10009014e05f800480a302f4002404f811a0002024c08b000100f604480008077020c00240398102001201bc07f000900ce03e8004806301ec002402f80f20012016c075000900ae0398004805300c4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3661c580d91c52388470f827701b238a40998e1f1c4238ac3ef8e0b1c1e37ec1698ddf01e2378213bc15b1895036635083791c1609dc35786a101b20b4c6fe8de306ee08d417a835f05e2199c1ae8d7518f235da357c6a1189637dc6fd80d905a509de6fa8dfb04ee0b4a06ccddf01b237822c6d0090b1a402a106c20d18991ab61b2836b043d196632c81ab05c11aae62781dd034e0c02354ca6d1a3e29ca26cc4d9043d1a9e004867f0d3d0e766298399073a0cac01c82228d4b2ddc6908b6e8ccf199c6c4437986f2384a32bc65721951a8e32b90c88d430de470a42f585ea36d211ac2351b891a76628873d0d37314447c88ce8b8b175c2e28c62875f3efc1d78fc08d2f3bdc47e8ef88d2b314447b881311a512ee17784bb0fa6051a349cf3305de3cc2348cf051dee32ec77c468f9896049464781228d1b0cdc2ae42398472313a345c2ef189e176c03683008cdf06a4627466d97ba2f64632466b98b213f46328bd917a1121e3ab84868cd317540e685a28bd3268c36f89c6873f212c4288220870730a437842ef85de313a1bec26904ce087a1b8c16702f62712179c39f18a50b9e429885504410b862ed85e8859f08a4369428d98a2234c68388ce850f20444654285905223dc475427993de27ac110414f829232240a74131888210f4631412f9f7e0efc7e040f794e2348c536400b850a19a413c828d05a23944167837d06e2002c14382e105ce38c470f8e331bbe0bcc0978de11bbe388470f8db11b6603dc3ca8c4a825f36e46e6812f1bbe387c0988dc0825f376c6e48dd91bde380c0978e1686e30dc46f48383026637fa1bec38302660df47018e19001638ca334c27f1cf50a167478e8d0cd239f41428e7e8cd30b44726839507b20e3613f8e7885a30e3433483791c320b441be8e048cd338bc1bc8e131c1638b47108c9d1c3d0de61688e011bfe0bcc169c2831bc90b4614183711bd50a0e1bc86690cd60b441698667050519ae17a8db68cd308d46e3466798a6313c6c3806f1b09199679f80071e81198e7bc80051ef519867c389a91f11197e81b84b72071197684d8b8f2139195e86385d321891946873827521d10e06877800921e10df61b88def070208d41708dca86e30df432882f506e1194611a8dc885eb36c46d982f50136312a323cc5117c218fe40c88ca8c73068c11f82388c6f313c121805f08c518c62608bca846b370405d8dc28463268454486dd138d01f6627823100fa08d2312ca890dce266c4e3461998b22f8444b8bd28c2f0cc41b2830a8c2b174c5dc86288c27314440c8c5117c224c4468460f8e722352305c8d118a117e640c88d08be72e1c5ba45f18eea1b6c36945ef9606346c58245ed9192314219cc3d5067117ae3128c588bd30cdc2a945e7959a2b3c11045e590e231322eec0690731174e5f98c508ba31e9c62545cb8aca159c11145c781b6037c10f44f189e213bc10f45c393ae278411245bf848e313a2dec2b1057632f448a45bb8c6a135431545b7a0fe2cfc84045b585c616ce0e4846c8b4f0cbc2b285a18aba32942ab450f878a143a2cfc14f044a0014210459d910a2204632459b910622246324597989e314c29685d50a0e0e6411880a30b2b01f411144c1940613022c9c99b044116465008590837306e42c8c99b14dd163e3be8a0314dd16365278a4b0449160e4ce8ae316e1009e6518236804b009c0128583006612fa2c5cadb15b208822c4c99d138d161e1ce8c528b0b3aac7604523899a148a2c1c4b518a506e60db81b9138d13f65fe84fc8b03313c11d8ca508c515fe2ed839e8afb0b8c0a7457b9092157e40788048aa342bc13790b08a9b32d4158453fa0121114805453d878a189229dcfe31fe914e6821826d208914ae868852a8a6f0b8c0a4453589c2187a298ccd50c4d14be26a86208a5b314c2ea839c84e709cc86d452b84e64362294cb39166e319225bc4b718a5149e6018bf918c914964cf89c68a4718d43144521838207144e2426b84d6147c628451d989a248c28e451f91ee23c228ec84f03373134438819b10dd144e3b9872a8a1f18d4311450d902a0892285cc4f0476118c6524509880a33142034507989e17542314505a0fe15a48404273a1aa09cc86b4503933628044b0895e89ff267c53844f393fe13ca27ecc0718c9136e26d8c4a89f7213c5bb44f78efa1e8227ac261055d13ce4fe8220847708ec62741918322067c11244db8f4233f43cf44d39896248c24c44c792ea2f7c57f44c5940622bc3be872a89871564665855a8983280411044bf98a60e84664839c8957267c5b943a18742314a253c2730cd9127e17182b8892f3134491884f092d12763118c588937259c4e3449998962a243c187a0892f31343738b8d10dd122e1ab8351043d122662781ab0b9e0c02211c3610845121e60688e688fb0964451880d100911de0d5855288e32f8c5e6446f84b22034425880488db0ae465c82b288cb110c21f822288c708d4627445b97ba2e64617445798b22f645fc844a88a324044418950889b249c4978c6488972f4c62c444995be2b8411041e78d0a099c0f382ae888f1334315442d8f4a312a215ca99153a3192213ca41148a0892212c7a91895108e1ad821e8843054c0aa8222883b194c30f441993ca27a411044178c3e10361ef83dd043d0ff631c88ca87e7)) (q (ReplayFast.packedGroup 6 0x312c48e87d70e722a2421647cb9092157a28fc8290a3d1f1e5838b0512de205c11247c3960a070457f47c194fa2a1c29447a3902e1b4a1a5c7a306951efe5628ac704411ef64b486cc8f77246c3dbc84f12291ed63a688f90f6323c468488ec8f5b174c31a86a08f53038c1b7424f8492093c23247a796762cf411244e789ce13843d2cbe10d3d1e8e04d87a185b2312a013cc4f004e118a3cfc84f170e2dea26cc4d709b11e6e188830a8f2b00fc07081cb0069148e19a830a80eb148c62c407380ea01cc30f478b928224523bac31506151dce11f824308c91dc627584e9043d082e1058ca904191dbe11f824304451db626f876b8c6a18aa1b7c2dd0582072415d436d86da0dbc10f476995a62b5411046458a7e404a22dc5630c8a157213aca8704ea24bc22d412d989604b464181268e2f026409447159fd23ffa389cfc51fb51c467cc8fae8ccb3e647da46618cca1982349cefd1e21199e77e8f168cc73b4c773465d9da63bb21c7c38f1d8109fe13f8e9c87b73a0c74e438984fe3a5a1aece831d2d0c2618486931f8d0c2618486631f610c26184835d07120f6c7b1430986123e6a1aec39706ba1c5c7944397872e1c547894397872e1c4c77f4397872e1c447744397872e199c76a4397871e1974761438f871e0e5c756438f84fe0e3c74c42fb845e004c1f982fa84ff0e1c13f8e848ecf12dc553408f845e036c04a825f011d1146493800708a1144e4ff8731045e22943a985128af7096456a88b10af51d964978275151e2e645f78c2e8e8f25243a3470b955e1c2a384cba50e111c6e60d89888e0b306c418465798562aa2328cc2b0e091546614888e85070a0c38d42f18506383c17886511c4d0e1e14183870aa238421f3c3e70cad197e32f86568ec741f48464761a0f642323afd07d21151d7683d908a8eb741648354759a0b241a23a2d02707c11d0e80390188e83401c80b4737a00a405a399cfe31fed1cb67dd8fd08e573ef47e9472987963e92182cf1d06091c9e78f83048e4b3bd478447239de63c22390cef51e151c7e7648ede8017002c75c471d80163ada38dce0f070d0a0e38d82831bcd1c6e6f18dfc8703437c1c043d9a1ba0e021cad0df21c50e3686e90e281b3036475042f581b23a7a005c0d900163a8a168c2f51d0d036638d838d07b20e5406c82d11c9d1c6e17a8e8a8e330bd47444381a1c20e02139d0d304e5195e86086568d4742f435143e7a1320f9a32fd09707cd0f9684983e487c340d41f043cfa0660f3a29cd0310a72197c81e45398a724122349cfad0cc70c247cb43cb9ed20f2a1c9cf6707250e467b283908cc33d841c4430987b619843318f5f06123dba331c6631ef919863308f8a860b3cbc18243779e5a0dda1afcf2b06bd1996793835c87b71c5c1ed86651e4a1a4c79a46658cca3d0a38bcf0f0e2b3bec389cee50e233b44333cebf0cbb3aa41cbce95071f09fc74043879c4a0bc213fc65104fe0e5c1c78e471c460e1a13fc27f1ce5194670685519bc637e211acd7704690fae6ba823487030fac1c0865121d90e061c090f487d70fac2a8865121d515461c090f287cf0f9c856865d21450f9e2a890b687cb0f94855865d21410f962a890b487c30f8432f904087c314e482643cf879e197c81f43cf8a72412a1e5c3cb079e0c247bb43cf8cc63e121e5c6611f250e4e1c983cb06123dd21e5c6631f050e4e3308f9087230e441c983091ee50e4e3318f80872319847c7438987120e441848f708723198c7bf43898cc23e32182c30507121a4c79e43898cca3d2a1bbc3e706ee1a4c79d43778cca3d221afc3e506be1a4c79c435f8cca3d1a1aec3e106ba1a4c79b435d8cca3d1217ac2f5079e0364725839285eb09fc73b42f185e20f2c1c883891c910bc613f8e74846b0ddc11a82f506be0bc41ae86668e1f2074628468d95aa204445186c08b3f1d5c05d874f0b3d105e62c864d082d18a6326868c8c2f000430b418984b213440c78188816708bc06880b3011d143e62c83c50c6a143c65c86288e1b143c62c45f1845217c22afc2590abd1c061178095078e023a37fc25903b606a40c445038002140a290c22f0a25131611784c484d7098413542d3838207141698520886f10d466584368dfb014c03084328df710e464484328def29bc6808a768de30ac465682b48ddf31444698cf711a1188e62c86291972188a067c25b019d189e3138c588c3f187c62c46ed8c523162374c8cf18a11b4e4668c508da3001c4a846cf90ee3132366c00112bd1a6613a8698825304a462546cb8f42312a364c79f18951b1e3d18c4a8d8b096c3b8434d835a0d32185c00106151b0e0018722899309640c4426d84da13222fac22f011d048e0918c4a825b04b46254125824a312a093c127189504ae0958c4a806b08a401a4237846e313a1a7c005069d09be13785f4846708cc6274215842a3132107c20f1899021600180848417082c626421184223132109c21318991b0612c880487370e6c62946bf90e6313235ec86d18991aee43a8c4c8d7321bc62646b784ea30ba1d1c3a318a50e661cc8c528d6b2f4c62c4009801230e2359cbcb18b11ac64658c508d5f2f5462c46a197a2316234fcbcd18b118863108c588ad708bc395438b80121a7a1bcc56b0ae2318a169cd1f139509de5ca85d315fd013602686ed1899) (q (ReplayFast.packedGroup 6 0x256e1e080e30952256a51fca8914e128f60ab815918c528ee1e183350f3528e606282229197313440c8b970d7120fe6268819170e1ae2297cc590c6a14ba037c06f18a520f64af838688bf25a413b43ff87fe334c200408b951612dc22f8a768113022c04484628e8b313c0d1823f046d0b4641f8e93189e313473f88b905a23a6c75743eb87d620f224ac4950e8914e624a85388e3320fc38c4661907619821c8c83b07210e4e41d83928e5320ec39442f5907e0bd213fc83f05a108d611a883f04fd036641f80d8861308d441f883b06123f6a1c4c235107e0e221cbc83f046a0e5a1c3c83f046a0e1a099c83f046a04ca38fc00b0e3d197e1f5865e87cf0fac1f343e587d60f923adc8cb0eb51d664658758879f12541e743e1892a40a41f04a2b91964152512c8cb20ad1dee3bd877f0441288e3bd877f05f128863c48a0314d9287e0ed81df043d284e5be8b8318c9284625b8a9f18a60cdc2174a0b98a2224447c828c841b313416081d70419281e0958c77025127d62e781a9060127ce62686cf1a0a17924f4c233195e08ea4f2cc591156303435947f991561fe23efce210fbe387a178cfe70a7e0bc24f0cac30f4e2c124eec1e105ba0ada4ecd087211216dc837907293a3313436d89c5925a1ae21c7c235107e3a4c1c749c387de0cb41d149c1950229ba36bc6f50dae0b3a4dfc3af1f663e547ce49bd9f923f2c1d78f950e2126ee13986a30a56265a4dcc8e91a1a239a44cc89918a126d65c68842936723e43a688ea936312dc1cc49af8baa178c4cf89ab970a2de24cac91b18a11c764b58afe801720fc38e89ab1d2226644ca800a93570bd40054999917239f2465d04f0fca414241fce430e1e39121f5c83f189d08d611a88cb18961bac1f54495a05a40ac24a8a971895265e8728380932b0b4406c49938f121d442b541d581aa075403441bf8dbe17a40df89c8932331646058ad7089512fe2e184be931f0cdc4c6c5cd0aa5262e16388710d61017602e8025006901d662c864d00e909565aa8b530449019612a80650b0126261228987891a124c631498383c2078c5b8497d9516120c37b483981aa20e22bfcc53066e15fa4bdc8bf0fe2088a4bbc0bb0eae10ca4b8cc0b15ae2f5a4b6c4b7153e10e22efc5df0b9e2de24b1c32f087e1bea4b0c96113021b324afce2102b6387a4aec96f139e071457e495b890611e24acc96915fd255e3c4878d0441162e110858b105611ba034c06912a525565658bd692a700fc01a49519516120c53a494f844a1f1c4b781c5139d253662c8c0d0d410b6616c873f080d202e606865b08711f6662587d90dc6202c4a5ccf50d8d202e4058c4a929324e467a87a280b7009402d8034928b173c2d145218ea214823d1cc5111ee1e8a49ccc5111ee205c305493796d61aca495c9c9037e271a494c935125a0acc0e48c4c833f1ac40cf86e892330ccc1854043808600d2482c59d0d851f8e2e584c2812302ac048462d8c8618b431547e18fc61f8463249018aa6156c1978087044523fe112896f139d21ce43989ce91e70ed4111479585ba1e52471c9630d99236e75282551d4d234e0d18567098518ee31d84a691a3314447c873d05050bc67f68ffd201d0a0e62886d31a061ba2099c28302660bc2467c0990edd233602686e7024921c6160887118a1232e1f5804d04691bf6752887f1d4d00be09481250dfa00bc11148c9a0fe2d5484048c7825200bc09248bf8132110c28448b99d4a091c753444fa012113c8054215989a088c3b780450429155e2ab8cc90ab522de626881310fe1aea45ac65b0c9a1a82458cecf1dad22b617182b2832f23b40cb88e691532e345b8488f98a2204c493860a911b259c36648858bbe313a440c36906c6087a16bc2d7056521ee57686b090db314447b886c90773d6c4bc8f5c892b40ac24a902c8ac7158c41d487792ea2c2243ac2c5057e318a42bc8f510ad21ce67989cc8fef23dc3fb408d811a101a438c819189921be1608c4d058e17e4628486d98a20b1c160860b10263132435c6c1044121a619a85a090c3069430545d985ca17641c5485f84a609ba42ec2e30289215e47d8c64908f40048094091812217d2422c2e30f2b078415744f580d61e5216fc2df09e905d635c81750d75210e1cf8b709083419483b908688b31164111483fa14a177c853483d8cbe0f9413986a3071a14ac1ec483b8ac2318a41cc2c10b6920de47c8224906b0b94631483386d20d8c1be46bf989a2e3440c8969073e1afa418c8870d7920be3728b8d1392345c4e5482d8e7a2872413c00104411ffe62586e313921ffc0bd8cf50ba12096398856a90472bfc0d28b06856b0abc65582b482fb1b944e4817d0bc920864b381768db31b64167481f83660664477481d970a206e4ba8177938e05dc4e7480b8dc61f642e84809970a2b0407048078b5a19a2402c6e7172a271a3a9c7530ad517062e085a29007312c54886e718961cfc49686ca90030afc16a846c8fff05ec0bb86c683171ac40c5860a81c31e9c3e340dd81ba038410f47fd92361fee3f489148ff3193432d86b28fef20a447747a984c21ea23facb7f16f10856626820f193e08523f8c31b087e10223f7c6dd059d1fae25680d708f11fa6426884904411f9e36f82ce899f1344267821e8fcb2b9c62c84ec8fa706a426447d18f1e) (ReplayFast.packedGroup 6 0x3046040855c981f0b34358447d835a11f2604c99f15021bda602c1ad08dd228e45188a504412ffe7df85c31f812ff662985db00da0e625fdc78105f12fd65fa86c097f3267c4e04bf78f220b9a4b8c89712e12fd60d6882b189e176c2a944778bb611da5f9c5d30c6a1ad25f7cc4f05ba0784244484398b22b2c4214beb858231345f8898a97d323ec4754be59e460b3479040d981b23a4c74d4bdd9fae0f247ea45e38bc6314a3f7c77f0fdd21ae3b4886a97ab2bf46958afe82f305e411245fb8ba617ec35a4a8f89062a3a052c0a1014a101a5e9c0c5017e101a194c3290615193e626891b107d11de327847680d307640344bd195b60bea5e7cb011a322c125e6cc4f039a0c025e5cc5300da12bc1cc4bc5848a09046314bc396f2342c5b74bbd85c2176c19b8cdd0aa92eee1be8b4509912ee673f83db189a3abc75888b91d220d722a6c54d05652b9e13c8ae6801330440044bb79816225c5f08954976b067c1124bb392ce09e43664bb181e213045364baf85de0b7447647b792821ddc3db49f385ce25043bb89148dc33134370816313e517c608685f0971725a44024b5b941e2bfa5acc18716b5210e4f6884284a7092c12984648be30e7c2f8484397be1d6a276c64d09da0b82392cb8710851c8639287211dee3be47778cbb1dc528965a286350c45277e5f08afe926b269c5b8483b98a22f840c541878d8e061c36541f595fe07d4581475b98b21a7c68986ae8eb33efc4ef8fc087c30f843ad439187c21d621afc35f07210bd617a8eb281b3036475a475b944a1d6a1e5ca2520cd0e4e1c9883b07963e9a498c3931f450f3e1c98fa081eb40941e740f381e603d22f1c5e3189d0b364988c51126a0b346254931989a24c462848a19142213c48d878a8b2f29ec2cb411982322d624f3c01513cd2cce08a8b3289b31ab410f84d90ee927d65488b8a919716c4465406981a601a2438c1dd13e90b1e16082c710e21ae24a4c94918a124a648e89288f531a1c3d442fb801a0bea48cc3651231162e08b858a877b019c1de4afb89d22bea51dc35b09c628ea3a9c9fb0ea5296e5008a5a89af135c1e183150c2d1f4e27287d293d327a4627474b912a1cbc3a5856a975b226c40688490d81243e44c827b121e0aba1edc71907b52eae177894108d91c5e38b8c4a968722545a149a5934e26941104ba9971a24aa5d2c975170a271a5cfcbe30d412e6660686a0972f138c272821e9727227c34f4b9198b21a143104b8b8e7e2da25c0c6e313992da64ba8bf114392466271891896c7408c1e74b5f83be2d76035803493cf1dc448c494d98b2279c5f18897129903d607a821e96b724ac1124b598f4e205c5804b57989a1b6c41f4b4b90221b025a4cbef0d6d2d1e2c58220824704ac6488122968b137426f821e8edb1dac3b684dd043d05ce62881730d61262e6288931103205cc4c546d58daa0b3a5a1c735162d095e257847884a3313c03685e308c6095c1288c628b17043c08288930b152d0607380eb043d254e4ba88048297052c63e814c892b12543ac43bd81a6072c4a943b987720ef4631406f80de313a515d00f0a7328ac80f8538967b3a9412b8ea68a6f01b429b49d9836208924cbce2102c2387a3b1d05b20c241e43b1865f04e6265c29586a313b20f9259acbeb0d6d0ef67df83bd1f812cce2f3896b0d990ee67e08fbf0772314a1dec3bd18a52cc663185c9048a118a597c9a505cd164e4d085928c4f31643108cd70c4d2afe62781e1157d1fb60ad87ed18952cb658e8221134a29b2595c8950eaa2092503c77d0e62225458b45ed940e312a2b1c819170e2bfa0b9cd0d0bd905be2b1816f02e6172a529c0c10445271677186971dd63c02420cc4d0dce271241ecc4b1bee20f23c2c3e5144a210231cc639189d156e3c28a52842f011412182168153154c054855a902b205457f4b2798a223dc1414b1d93ee27ec1104b1793f61d542b54b0b8cde1a2a57dc3d115f30c441a8891893c32f844f0437982ae05641bc84208d233c1c3488ee31dd50ade15b8c91055d0bce62982f3198e161a3bac33107861dd257bcc4b125a2bba57ac0eb006927064f689c095e3087c2e3803495df312c54486e70d8d2b9e5428a6e95c3039c56e4adf806600e40914add816a17d256dc0d101a6087a569ca2520c92b4619b86fa959302e45534abf8baa0c0255ec91f17261ada55dccc108092ae62e78552956f1e4c3c88220956b0c6c5524ab3828a323c0a347d383ba1f4a558ca8b15021012557c8ab155730345eb4aa9860e1bea553c435198e10ca552c4091906100a551c0ad076e088a54ac94111cd2a4e25a8c528a5b01b42964a8f951629ba528cc4f14a229ee6298c4f00c617542c3803b0a0d1e8648e873f0d95026e04d87a094d30954001822294cf2c046828b0694cb22ac6058bd694c706a42a94a618006089252ec9850d990a16142822494b72b4c3de4a57989e08dc63e823894ab1e0c529ca8914dd294603685968f7b266c3de4a4f970a253a4acc2210ed22562526ca8b15021002525c2ef11dd191e3238c5094930ba418044d398961b9c2694921923624841074647913e191a523c14900a6051250aca1501361012521c7930981070e4ba8b85139e20740e182248ea71e243a94a4198161aca2e0c12500b2049a2d2c5a50b81107662c82610839)))) (q (q (ReplayFast.packedGroup 6 0x31623c5c8990f1514862908c4a85bf03c416f453d8a7a31622f8c1030be1046608e81189667043459948a793de3322216cac7193d0b5e39882d686e310b4625416782ce0dc2193c30d064d21c64388c4e8f97229c563882b0f950d661838358868f01bc1a3434580de0d1237cc06f18921be21a1c06f0685342602281550486017c04242db947a0b6c6314a958eae2a52682c42102911b563bd815d0da90a1e1438c508397072c0e3821e995f12548098cae9a07224448a46679e02199a3d0c7a1189534065c2897515fd33fe415889311d533f65a2862099ef1df43c0822099eb18d43134b89953e324a499ca91171224ca5a4c42713e916162c2865c926724cc5a44cf39502267c53b4ce5953e255c5394c7798461192109cce516dd08461098c7704210b461688c7c97732ee463e4c839f96320a672cb8510a621544ce8ce4992f1a1c64b4cef8d2e3c020c9c1931439335666a84388cc30cdc33049ab933e2b2c4d54ced896a32ea65fc10f197d05ae17182ba82d3387c0b4816a911b214c173899d11192b763da87f704491d9e04a8adc8caf195c3b34ceb856e11b406f837c8f7331641308687187107ae0f582070f721d9a674c03d024932861208ca099cf0f2c83b4c9789520d4c64b434980de0d2264fc893193d01c673f8c4d189e3a4c45c807099cb179c5bc4ce19502267c5374cdf878204c421c4cdd82e205ba0eac36903a9336e78c837699b341fc4ee908099ab3084529c03b14a5334e7578c7c96df2dcc6968b6e99770f7c65d4ccb88ca10e2664c7351979279e20689e7043d331e7e48c82867f0ba419f4cc581e22fe2661c21508423272038c35d0b09015602a8071154d3306026804b138d32fe3be8ae6997b22544c94cbb816a10ba65bc5851db1276e2c286628eb33efc7e0875913b6319265acfbf076a3f024dec9bd190532c62938bd687cf2b4c85d83e686bf3c541af4a398872308451c4caf96c61d7456983e7a0ee421c1f283e682d705ac631430b86620c2a065c643019610e2656cac11355198661083ee872f0e5c3304cab81d202d40a24ca78dc62722651cacb0f3d3286164820e993f20ac5a54c9d815e052a16dc2db0291326e40986ee8d471a8c10f4c9997c625c264bc3d7090a038c23c4c9581722aca649ca81133e29e2648c975170a2fc457f43af875e3e52497c92f0d6d323e4498895044126064b98b088c7f31445f8863e91c7260447147b791561eda646cc4d0dce2e340cd4c8b81de2112644c2ef056d315e62b8c50990f2b043cf4c85947a053a62bcbf1188320640b94c0f98a2088462788931022303c2da42df8f060b7a143cbf1050d148e62c864d0a462f761be861e89931c3c26449bd9f56314c7cf8fb313791a4e4b986928dab0b9c36a8220939b096c11245218f021b7436542d7912a148215ec2bd05ad1a8e20686168a571a8c2954763939a1d8a1c7cc5718820e3a1f5c9cd07d51c4e5ee87128e672f74399453b97ba14ea11acc4104690e266208388872f310462b839682673104099458598ae161238fcc570e3d002e62b800b1d923b82139c9cd04e514ae4e6852a99072f747ef4c7f98ae3b1a63ecc571d8931ee5ee8fe0906f23dc41b4c79831e13224ddc78312290c2662b8bdd18823eac18443e7939a0f9c4dd4c7593ba096c12a4c73970e213c5b84c7197c23142442c8850b9e2dba36cc6f50db131be33186678cce0d7a5c9cc5917c22e4a636cb8716ed31ae5c28acb16e131a64a08c6791221eea015c02b006e160201cc0610072294a259c4b30715318662c89ed173d317e32688ab18b12736866865b219d0e8e2e18c530b9a0d9c19b84a9074514b62968c52849f093c1298130885b10b4678842490c306cc430437186e205ec69089cc98bb073c6274c5b8d6206443744c579d76226475e452f98b21a0c1e6852e93af3efc4eb8fc09873316461c861e98ab00dc1114c4795a641da349cb3b160d02de3498660811f02dc1e3808e988b11941e2840a907b314c25a806d1079310e1108b1d0d9920f662985d506aa0e621c3cc41070e20f2620cddf01e2378229ec6530a7930fe54082790ded30f61e78fb698772d8c3c2499d933a268c1104c3999c217aa1f6c3ed08711f7e44d889d04410e1e1c381330fbe382a531c771066e298a61bc7710dfd131605d84c49847312c0aa8c22986b00e46114c33888602bc21b4c3186be3c0478a4c2f8786087a616c3c517c910c62178cd308611abe35786b297cb11944b18435015e088a5dac69b17690d7e5f2835e8cc32f94330437797ca0dda393cbe50e4d0c165f2830486132f9418446af9a1e1aba615c22308ca0c5c203432787860c9c18540ed81da019c01a48cf8812101418b88ce985318bc3198bc4984f0cdc31480810aa52fee544858f17f629ba612c6330d311e5634287949847312c022812c955727e45554c218872015c2174c1f8c9a196c35a447f88fe0f0423c4c1d8982096426c4a4b98962a4437386ca88e331644f68470841b3134025820c8eef1ddc48e891491632b3c5a546919e0a1a4434b88b08a9b01b40a742b3856615345254c1b97c231424eec5770af2088a3cac9dd19221e52443cea5110e3a9a534c57914d127660ba89d90d7530667df8fc1025e23ca60bc9570442268453a46cf8d9e33cc35d4a698aee29a24c6c98d0b9a) (q (ReplayFast.packedGroup 6 0x33441d049f18fca133468048f398b2130434f473598a21cd462b48db89c22ae2436cc6903923132432cea51d4e313c46d8d6a8f9302ec3e48144810731644558a4080f701ec0418a56905f06fc112473b879210fc55244c788ca2a92103ca83166905264ce8b330441034662880d10fca35b427040d198a20344432814906aa31441b38d6313522a0410386f714de1cec07884c712ce21cc03684b70baa14dc0f0885d02a604dc03e8d05077e20ba432cc5913da34ca431c86510c6271a417c32b0735081e0a4836713de27ac3f489ed13e20d5462887651ac6246c1b2836b1352175444884c703c203dc6818915096e1a141be8b91192a0bbc103861f0ba601b406a8ab30576196c4688d0513d202ec436800511d60894181882e898f12d43c7806d01e22adc42e82590c7d03460a4836706aa31446b189a90baa23cc4e089ed113e1e3c39d84b7098e01b406881490baa299c0a48367135223cc4e087930f222aaa533c01312b90346630865b0ace263c2d381a901a12576326833719da1ab2479c14906ce31446b18a811352175462c88f30e761bdc25b806d12ba309c31480130aca0346356842101a1275642b89d506052576628814906aa2a044d4891b10322fc45ca881b12ba33ba479c1490baa278c009864d066e33b435648158f1e340a401cb951a8918fe05a86ac898f12dc03687930f222a042638bdf12ea2e543b4881b156e299c40a887314b60714112830704b60e6c1df81a30af215620cec1530842066e1df832d073505260cd8c5102921f946b6414983363164628814913da34ca0a4c8f303363164628863f0baa200c0a48c5111e631a20a4c06d05c612d44f6819d0cb6159c06a8a47029205542108d2b8b962d6e196855c91e723cc3c18c4a91e703c40cd8c5918a2227c31f8c610f1e196c2b385a7096a108429b43398952018c03583391471165e25a83248a5b1b9c2f240a38292028c21043bf877e23ca0cdc63f0a5a312c491878303c2213c6258a8509aa175434288070b462e3c2d5899f033514b606a8b5b00da12d40f0885d0a6e04dc0a985968147028c29648b7916e118a5adc78f109e314448d8d028b0f161c051c0a3073127a61778d608c8f034c01a463f970e314431f8c59113e246c3238bf110322b2c5ad869e8c7f213c2708b871af63144448863e834306844f4463f98a22fc440c891b0baa062c31f8d2b0d0a3532695c175175a08944b98afd1a5635f231fcc51123618fc39a89751502355a6becc5117e2062c0ba82550c5135ee5c38c5117e220644ba8afe9a0725046814d798f1e31a26a1c0b50e010f561ea8d429a4327b46904d7785da0e2a1d3c32d074e0e926bac1a1044508f60e6876f047935ce034821e903f06cc67d881e9ae31cd431f4a4b9236206435d483585aa20d2355c2e90d551cee4d48a8114ed066e6258a4b0dce2bbc39d819b0bca05e6495817892a72a444a94bad98a2204c35d81af0ddd1a4e4158bac8a1b1e9c58286930a1935be4ec8b049adb316444f84709a67316444f8be31a65203e51e8150898f2e544078ad5098d2e6662c88ab173135ae12682229ad3018c2c34bbb970e2b2c57f4b9f8aea15bc631419d98b2227c5cf418d831a06745dd4d6780ee1ab2244c2e909112d0e3c88b429acb2a7c3c786a89ac7312c39f84d283bb07940ee4d61835a0c02613c64d184d325603682e91929357e0d189e9849a27a26aec1a3047934464748d1111d5356e4d28a789ab3164c4024d578bd2179a6aac6d70441354e3258c629aa319344c74d4f8c9612ca6a6c5b10cd1341603e8d04802719340094d4b814202b41cd45678346159c2ab4aab91561da45554c95896a32520eec1dd043d19767668ed70cba3142699c6a11a661a7a64fcf0106ed1e865f88811193e22c23bfcc4b0efe1e826a4c2cd0259049e0258485024d006e00d8019003a08526a3c759000e0ee26a2c975138d350e1b1830a9a8301242174d3f800a20da4e2cc1904b62ffa389ced713891c4629c8711201e1c4c38a4d3d816a10da1c0c74d11e109ce13983809a77267c5b949bb923a26ea5c4c78f171134e61be816a94cb11245324d379132227c30f419f833e31420b4c1691c4134d648e828c944f0c1c513843881eb403c07a416b81aa05aa692c0d704ad09964988fb681670994059419f8e7e24740cf4a4585963092351c4f10d4520b6522882c9a4706bc1124cfb99f623c2690cbdf1991347e39d8a45143934764088afe9a370df416082ba99df224441b86ee8cbb1974677414d81361a3a068c0d102990f66448883711a90e361c683d895572f7c5554d17938a0d7a3d0cc4b15221b743d0474f8e7a1d3c3624d1599c618820b5c2c1039205aa689c13306b9343e7e68c7c9a170f5c6854d0d906e1b4a143cc5111360a1a3bbc8910eed342e326861e99073e546414cc9958629920a6c0b5029932fe8019012990719946418fab0e21327e46c88d498f741fc534908094c730344aa48cf8922233a009c013001e298a5ddc01700262eea61bc267002630da5e8c013002a2f425d9c99b022e2eca3dbc9230f6d1c9e0818cbe87271c9c1c94305860a0e4a394c7270e510e56182872884e709cc1ca438d84e60e32399cc7b0e6531fe63d8ff298fb31ec7f842f585ea31fa06cc0d918fd0dde78d837698933ac463e4a25944a) (ReplayFast.packedGroup 6 0x1084232877318ee017c022808505960b240a780c911b5282e46f860a91cb1e443c987691726314216fc91112260b7c13087930f22314462c876917c22e4c2258a4311ca2d2a16fc2df1222244c628879118b21e4c3b48be11726112c52188e516950b7e07881d70d0a0dbc16f8c4a904f314439c8a0a8f7f1ab4334444988921a14488891318a61e443c987830f7e312c171806d00d22cd46288d391696209a224cc510f2231643c9844917c236125decc53096a0cdc5fe4b6d962641ba5b5ca811a891f8e26587e2825720645c387c2824b026c0924129989604a4095804d058d270e4e1822296c3365440c89d91b211a6e34d822487d73fb48018743092a1d746c583ea8a9315241804b35835a2afa3f3c84d0fcd24de62c8acb0c3122a662c8d150bd519e62e989548a2f06b40d588e6819f05840674215989a1fa435c421185f222a2107c3cd1571022e62584211ac2088a041ccaf139d015602a889118a101564278c4d0116313c02a83c9078a24dc1e383c3007e087c0d48b6b0cb6314c0418bbc8117313c4278c4d16da2dac2d68c5d032a084402a83c9078a24dc32d84cb01160f041078c4f16d601541e483c5126e196c26580830b4d083e11184210132295406a812a81170f141e4897d151e022c0788a410446020c2d34055909e313c6268c5d0b5a0654108846516d62d845b6885510a6015442782c1189901566ab897b156a2a945458493091a08544bc8cc1166a082c10784cb0a2e09146618b1d098231646298d530dda0154253867918c5354e3218d52998725f4547808b01e2330a6abc5d30c6a23ca108c84f189a313c62e801b109e0b046264195989a065411f821080b7016c10f47498e5e1d242b54cb3839a2512192cdb1064916ee34285ba85eb0bd475280d904fe39fc73e8cb31d4d21666278c4d039e2162502c3c914090d06625804d068106760ce8c528f43224c3d04d4d9aea313a677c59319dd27ce45589f296bb00445ae473b93da1cea5d6cbad189905f60be8c4c9a5334b46ab4a6393f2298a4c9c1171b511fbe08187ee89131224627481f958a264a2cbc199103d06862cb8c52831b06846274127824e312a007c00f0319342e1aa8d4c948b124c5224cfb9a1631623bbc9410eed2e862f18ba08a633164298861e87a7316435a8d290d3d02ce1e980b2993b026464e43df87be09a406d8090915f280c45743dd99f623ba030c3dd00c11f2617787c889eb0da427a406986d601a261bc00f186d2ece0868bb2889f113c80447d18f1e1f443ec88088feb2e6c3fa409f812e027c2a94dbb90220ff2658c66d19611ebe3d783709b732b2c5c9420b84163132070cac317c2038230ac65b0c2936de0ba88608a3b31345c686e70a3936a6626839f171a36a222cc9790801113e805844f08b136d644f8be10d6936ce18884009b630d9c629469b8d36314266ec06308c505be62782e30c6d05b60b78cdd02da172a6d7cc4d18a2206444b82cd0c2605d441b4dad989a24b441f41bb837606f44e54dab989a36a6406884099e312bc0368a468e2f054c38b4329861a0ca2657ccf113951a6e39c869a8fdf268c17387ee9713278c5c440c58aca031482d9009195d35d6013823900c635d2016c239005a0c02277c4ef16e5369e4f48da5995208ca6d1c443080936860d683009b3f02545704d9d98a6176c036861717f9366e0ad87d49b3312dc25486a89b2f2b2c6394d2f90322f843e14b9998b227e45cc8d2f13c93656628889f18a2206448d883a816702540594d93896a051a6c8c81917c22c12192cc5309520c926c7c85711221ec2454c84f115136368018743092a1d7432f82730a560f946c5d08720ee2b4c5b18d898a7e404a6b8cd7118a1361e1e18311080d304625b84ad14e12976608855291b70bb409847f98f26130455b87f914ba296c1838cc911b529765f08c508ff31e4c26087910ed21fe217bcbe118a106c63c887930ed21fe2052cc4b0252029421041a58362069417b499392d22972457c8af13251f666258a890fb1361662c88971816112a5adc42106f22d6a53dc41114f534ae69582229b072c2418385690b41265604d89950d6129ee53d84649b03231c2324d7f93da0c6c39d4d7d95b6087c033814e8b2b00ec2ca4d7b887e0cac4b64d73989e07342e789630c6e35aa6b6cc650a522d443144d6b989e1dbc11181a314ad277e40c89de9ac7312c11f876f0842358604c85ec9a671ab46b94d318462277c40884c09a3f13045db4d0397c21da45eb4d01812a17b2666c095043d2f4605a8bd08ecf2b6c1de8767043d27564a089b893a72cdc5a685cd0ab921860c5886104491aae62785d500da1aaa17fcc530bc60bfc1cc8617999a0e6a292cb850a4912ae25584ef9a622dc221acc590c9a1dc4311430393aa274c181406189de185a029c06100a610d22d9c2c10b652d7650f8b5c95772aec20146919dae3bc43484a3f933e28fa636c01f003202bc2328434988331444968c4087db09ec63643e987d20fb2677c22112ae1f9a668cc4b10ea04b2650c3c3066a1bea64ec443015e054c067440b863a102a5efc33718412e46057843700c2051a59acca118992c663738b9510f12ae62418d24913b22742b54aab970e2dc2541ca911a3d299e58c906e9483054c64e4211842231321c4ce0b12be0e221d0cc530736))) (q (ReplayFast.packedGroup 6 0x270e62983ef0bb635a44e140f3933e03ca577c9a919592aee2f1802c924b17841c546b7970624945468bdb0d6d2ab603785e3060129465838d07160522765388d2714dd21ee40c88788f5f267c5c284ee8eeb214c21645fb9b422d2a11ec23d18b1133e32d85fa805303ac01480e7099d1c262328aba8dab312c48e8a030e6222743d786a889372a4424d468b8e720dc2264c73904490d0e62687e903d72e5440c884083b333d462c41b9971a21ea079ca8901e2156c6938a70805303cc156847501aa00a4625855b18be0f2469b8c50805303cc23a82ad054a0354625855b079200a431a81d8805300a462840978c6a0762014c0f308ea0354625855b01e226a462c8a890b22163c073802905520a940dc821f189e07ac6528c4b147e349c1e484b7012e3164619834314a210fc40589368687312c6268497103107ae17389bb0d16314a0dccc1b0cde132424b40f381ce03ac15482a518a606e41548c5301e618d462c8c51113e03c43dd877516162d020dccc070eea087a079c0f301de2f2462c81b918aa0354625892318a603c451f8a89133e156c57785910b1e349c1e4830b18a22d0444f87bb04b207ac26086d5155a1fbc384834298ab03bc06a8c4b12f20c7418a8b411512156c5c682590bd213020dccc4d18a62f2462c80ef01aa312c15682a901e231545a08259096a2a244cf855b0b22163c26082e70fde01bc0dc8b8f0b5a34ec2f183228373267c5c288d5159606e45bd4c558eea314a2adc99f0ab5306e63c81a9189d301e6268c790352313a5e4cc5301de035462582ad054a03c4544899f0ab60f1431085910b1e157c1738c6a81e70ab415280f318b218d431340f398a603cc06a8c4a81e703cc6284bc7849e35325a7c635078a2d3a0c7c5ab0baa168a079cbc701e6313c1528bc9031d2f1e4cf8bc697931edc6264bc7923a156c5018a0113e52d3e329862a8103021c04088da966b313c1218cdc81e72034079418f831e1bfa406c31507a906e62f185a2830f31344248daa82f32a2462686e712362bbc26981870e6206e45448c4d0dce246c10a87e9102620342f2859302f11ae637386b895531b745d2493d927a0cea167c9a7059d29965ca8afc94b7314448d8d7086f30de42b6857314791b6e2f182f28abf28045018a5b189a0e7c5e48bc7189e175403682e303c20c040d6855f09821b6c6d68c5094b7313c0e685d513f212d45df8bc717920f2460f8963186629460b78d6a945f18d44bd4a0b8132368a4a9ca8710ad23564cf8c6a911f26a45de47658136343229ac819042912265018a010fd1111e62781e500ce1222189c9570b2629c20fcc3c508ca10ea0f9cb45043e10340f6c3130615076632684468367193429a404383b20d840214193912e267c5408be113da254c62581f911aa25d440c8acb161220746a28873038a07b40d982250e7a064a0f6c97517c220645658b0913da07b404d8c4b03e61d940e9848319e51d9630988cc83e72f843b2897510322b2c58481c513da07b439e8225169e07cc6328be1159620644ba8b09038a223c11248d59596301c5eb41f981c633120f6c1f3143a23540fc81ed089927560d484c290071b7c40149cd98b22b0c5c949118206164c3f3490d93aa32244dc474f906e109c3a78224920f1cf436248e594a2314a43dc99f10f5237e0438c548083037c0208b5c91b7313c11c8c81047521ee42784ee8dfb1bf44e688648ff30df431545c59402280c260839f126903f633e8d4e81f703f407d85c51a9d1c4e1308c511d9a1c4a34cc2c50d311d9e2f3879e847b2b2c11e458d8b1a000c22746a7989a20645c3812b073e35ba30cc9e319e517d632d8c0d0a611126575887a87f32c7440f43bd906e3142193cee30d2e31ba16fc64d078a258a165c3c50d3d0a3e20c8b48847b2f841e941818906022a053c093014e17d2064c05f029d02a662c837d1151027e06481811222241c4898793013e1da4521823d013e290c4fc878318960a3c17183c91222241c5df8c51102235cc054860a847b31445f088110d1a186446f860a815323f464e409f81e21e0c62582c1184608f40b5878f051e0b8c1e482df0892173c488890d03ae3164270826704d23144165809f035a068c63b80a912c628b451785168153088c2108c9d11fa35f41ee8ca0813f173c054809e851f193462c865b03021e4c3b4861918a108f60c08449122203c4489828f0d0a0a6c1538c590f1e1e4c3c189f914860f243b48c4b1b3e08f460d8c1e847b096462585cf12c608f412c809f035a1a34628423d8ece138c19a8ca114ba31da04fc5cf013e087c6be806702a608f2064c0c90d0a31643c887930ed22e4c62840c98b9e244448380f103ae032462c84e10f1e1e0c62582e302d631441338269078a193437682cb064e05642468d7d0bda000404d8dbb156d0c9e22485cf05c619341938783189605ac62881d718520b8c4888913077a000404f82f7156d0ef61be806708c50c9e25c86a685ef06b445842cb98b20f1432686ed18960b0461182e3077a34e42918639064e0fe404542c98b62108c65941b181360a32064c8e51222241c48987910f2603243b48c5117c2340c5a58811141503263c984c103621fe40d185cf09c22adc3c984c10f221da452d82f7060e1e3c3c18c4b0f261e440788a65155e15741e289631552) (q (ReplayFast.packedGroup 6 0x31322eecc530d5a177410f45358dbe14d219ec06d067931f64ba8a81139d317e3738a89139130b67758c9e958f013c6744133826631247498d128f6f1c7c3db430587b6198c3908aed060920264d188088bf72b1c2fd42359a0208d2575cfcf18f924c67e78c7e8e673f3c399472b92621caa4cdc9311f710f3e1e7872a85eb0bd476d400b85ea002a06cc0d91db5198e06c8edc87b70364005438f871e198a1c3c38707b51c661c38718826704cc1ed4965972a266a443c965044110de57584368f0f120c443417982f2312a191cca518a60c8c0d4888081bb005406e46c98d92312a36ac68718590d560818c5e831f1e1c36a40fb86aa063a072c0e501f507ce24581f292970d9c4a54c9993da3262656ccad189d189e3c486269a6f36d462c468b8d16312a0f6c35103d9025e1e280968e2f1c5c6254abd8f0628fa1abcbed157901061ab80409223041448846af9b7231620c4c1c70311048e0918c4a8ba31abc62c45b98ba2312a247c48f0b711fbe08687ee9327043c4c9400f83b6003a69ac8191921349e54f8b1d14f1345658e8d64933720643d3897517e22c2240fc99b13ee207a29acc4d123614d227fca7d09fd34361a98322965727fc59547b78e421eda182ccdb06091ede3db83049a0f2e34681c99f16e13406099871895db3b8c34b8aec99eb13cc4f2479b9c16257c11a43c387861e6a66bc9a516f506260d4818899ab31446268d2f1b5d290e544878311391b3e3678c4c924b313c17781ad1b4d12f617684bd124922ae21f8ab4905731443c987911156302c521882b10a61a32521ca431a050cfe036833e8da3249c36841ab989e176c0d58a4905d201b46d24ccb878a131a178cff905e12b165f88ac497bb2f7462c411997c22b0c07082251a32046206ecc4b01ba3402650c891122e3282364c6e302ce1b2262bcc510e7a315a0a5c89112821ed2029c0af00a6052a52dcacd18a2179c3ef8a5a8baf1a14270862a85d70bac14c438b897a175c1c54cc5892236ca524cc4f00da176c5244cc38bb60c8a23bc33308ed17ce56085f299832f84454443392d20882055c0ab086532ce1aa81e1031d32be625873909a532b60368506991b13846a84b97972e263a4a5c68912b517464a585d0842b31340868103172a1b7c10a4c2d895e03bc1e6847896ff2e6c5bf8b7a984b313c0368abe8bf3314449685f896bb369418043af9f56314c395872d075e0f3a01fc21f0d5a00fc5ae432398a612a41914c1b98a612bc5fe4b9198a60cc41b283988f6f1a4466d4589970a25a42c447499512163a318cc0b112e2b5c2c586308c4f280c3a444178ba62f8431342a98e620b9a14cc5e11a9d027604e85db189d02766278417055a0a940798c1b002231bc25b82a90532027460d80f301aa312c15482a518de0a641568011066e12dc65687b7189a2cd41e18cca813b2ff403689a9013a0d946cb8b9112c6151462644178c9a196c49b8c508023005c0088c5909d2105a60dc2990552313c60d8b40977328e42ae4b3b930a310a2dcc2c30ce616e46124901878a087c1be8d9e8e571cac7d58fb6891b220410744538c9a30b21aececd0d210c9e54d8d8e83ab25e418b852482870e1c1ae407180e231340e48c4e828306ac35c407198a601c41c38df5189a050425781d510660df45fe8c4e8283050425a8c52828301c448081331c160e1c6fb8141153e28fa0a0cc5300e204cc7058c4d0c9a0cdc22981410286313c2c083c50bb608fc193445398a60cdc32683c5085d0c9e66a839a80e32ee4038832682a70264229848d080d05460a980af02a1292662781ab14910076011801d098d1c4e4b78b3b14a10d7e786871306bd197674d8cd286ef1c4c1bb432798a23b3432e8261064d2ea60988aa4920304cc1c38e0b0ef237da11cc94310ad02fe1118465065e102405f85a0805b00b4480823889db2dc427784ec958b2b1438e4b938dce2ea2009c5db002525fe62c864d099a143a09dc99f189a2e3409d496592fe25946214b5998a603dc19b896c95db3bbc782488598b219341e286228a5b2e34296455b81e2156c6938a3e886b31641e28434886f31444b78aed1a1901d662c83c500e904ee6258a890dce32340be8b5881d71f9407580e70ee231646278c89115604ec442885510a623cc5f08c50827703ac0738b970ee21f940798299055231bc6278c8918e6313425b863902de04ec1e48b9318a104ee2328be5086e04ec2a04cad8c721edc626454582de35aa2a0c5410a8a0c02650c93b12292bbe1b38aee910f2a2c539859114060c4a37ec8870df9301e6038c4a991326a45de4c8180de26a419b84a90bb60e62549c91d13e61cc4457454998a2227c69a45438a86152217fca9305fd31e64cf8cac89f72e1c27d41b38366316263bcc590c9a14c25b0cc5117c231345c3812b12362d82637c0ef01e228fc06a8c4a927b245c49e441d98b2107466b85308f370cc43cd4c5f924631443ef88190e621ac2603c0e10fae1a2a404c6d910111a2e48e868a838b07140414bfd98a60ccc5fe46b9980e313a08fc6b9189903ce06a8c4b01de03ca08dc11f02362022413c91d104d31566278c1b80da313c0d48c078bb60c025edcc4d0dce1af25e4cc51113e182a5a5c24710fe31321fcc2210b260fe222ad00908aa402a585c06f035a2afa583c96f0449) (ReplayFast.packedGroup 6 0x1460218a9700a21e0c53884b7113a08fc121837517ca196c49b405185de01bc0e48580808701bc021812100b2014404987730ba6029c5cc865b15a2314a049c1c905de1602028c05918b2024c3c1891d00a202b43b9876f08121fc44bc8b850d5e2b2c69840ad80de0bbc0e48580814331645618d3680b301642ed8c5280a3110c028840480b30724021813f0f060bbc48e806f08c602842e980ff0ede001402c40a18ee601bc202840900a21dbc05680a105e60e6c23384b7147d01664a4869a80a3026c177806f1416014402c83710f66364c6294093907a051c2f1815d0126051c11f8243008604fc48e80eb0ba6057c177806f1282033c61485e118a5057e3b78c2b000a026c5da415d98b226aa0a3c0931952010c090806f13d2051c62c86af1402280c26082e70d19051e049823f0486010c09f891d01d6174c07f876f1856001404d8bb481ff18cc177806f048209144a080cf1852354c25c8c6d01e6291a075c0930ee60bbc037840508120c5c3b7805100b225046c98c52819f02bc0af84a5028d02ae18e86350811024e177806f03921602021c09318b2010c5f08c591596237422540a798b234dc3508a030ed1024e48e80930156029c3b9860b080d029e03782ef03921602049c90b01fe1dcc48e8093015601bc203837b06e615fa049c0ff01d6010c3c1891d00de024c04d83fd103205840ae87b3032200143b7805100b212ec637857c812703fc07587731952091c11f82430126010c3c182ef123a30ac2038d8711fa25e406781b50fca2b2c5678d2d10f619340b087310bce26941148b6f06fa2f7455682ad0cde029c10f41b58ee623f406786350ba632a40da8783123a01bc27d81610e62230457f8b0104020bbc48e806f04161e0c1028a1314fe3274363420b96de314c4d282f70d7106c66298337096a36720b0c3fd084a1c3c02582c10415056e251826c81ff0bbc03781c90b01024e48e80ff1216024a07fc0ab01fe1dcc305840682132a243c182ef00de12643d587b302b603540a740ff85de01bc07f8c528127024c07585d30b621e0c177891d00de06c404d8161021106c604980eb0c5e0bbc0378c530baa123a0b0c15d0f66316c002876f00a2016425d8c6f029d04261fe84250e1e206410640cf815e033a075c7730f060bbc48e806f080a1024467809b062e10943b787b302c2014425d8c6f029d024e177806f01fe314a021c91d01262a24021878305de01bc292858912f20b64209841f051a0aa407540ff839a141a075c0f30eee0512049c043047a010c177806f012604e442981cf0f0624742c0877305b225e41468731165e179c6218a3318a62cb46d08d0c812707243c182ef123a01bc201858101260b64121823f09d20c5c11181b10ba616fa021c90b008502ae544878305de01bc04d84990f5603fc08487b3029d010e3c182ef00de100c16c860b00de0bbc0e485810f06100c16c891d06220c5c3b780930fca1504075854910e2173c0218b5d043e151c05545498362174c2df8c591a6e152435b460b951225e4292437588a6322460841b183621012049c06f05de07242c0878308060b6418b876f062235cc3748d7300de0bbc0e48581062e1dbc188891d10e2232c5a08043043e024c570860b0bf20a9c144870f128a0dd410546e98b7e31645658d370a921ade35b8acb0f060bbc0378b6f16e22ab45be866f128224ec27e8b41148e29fc60845bf80de0bbc0e48581047e090c48e828d0c16026c3878709186e2d044a08a4709721294614448f813a123c0e4807d08c62cd407e8c2b178a128c3bb8a4688030c7431a840089f70bbc27d8819170e178c43c85bf08c5152648e86e90a92204439889a48cd3072434282bb0cd209a413386ac8dd32f245f04403989e07243b9858085b3247420182d90ba61ba26d4c0bb10b92bae3d38b088b1b163483049bf9a1e26fc5754c638c921904631440388122a942018c4b01362a5c48e86ca887711941e0843a9b4f13342d345dd98a617342ee4da590a62dc26d1cc53073636862ed8c4e9b3f190c31786229b1f2bb476786909b17027429b4827904e31424c2c221163a26143de40fb89aa03ea6bec2e30a9935d61e285ba9ae7174c5f088849aaf1a1c6ab4195989a16b40ca8a2e928b07844a24ce3827e272a3fcc6350ff133062aa8ce30ab130be0d483c7185d2fb62ed8cec925f2e545f68a87125d00265ce8008915b035445649258ba633023d2c7a518b10e9e2ed806d095e0e9a476c8ed124a23aa5efc64d17bd306660c8c5293cb31644fe89e48e6735a43994d7195d635a67d58fb28937010410f42b1859a246c15841e98b26126c110405d83d201726b0c68509aa168a688c9ed079206ca60dc8ed13d2344208fcc4d172a047a00bcc53002e00544408c1a81930554064439d8bc601f41ce4c4984f608da1c3c38718923a4c0a14d5781de0b8c1574b5d96ba313a618cc510d2e30c26a8c5d317c217aa6a2cbad0316260611287a7130129e653c8c4e9a271194202458d8a7216348074ced989e01b4171807c978f334c4cc813294f3110c21f8bc68d6b29f453c45278cda149c35a4ce98bc617545bb4877972a21da652cc530d5a2ef241ecc53066e20f2612cc4f05c6309264fc64d066e33b263fc64d096a0cdc2184535989a2e5429a45dd866e12d42ee4a4b9496))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc48485e712d212641a085891516297c3de830703760d6441b83dd035a107c1a68cc11ac6205c2cb85651605015e0708c4b18a6015c00b84f506f9015e09c885300de038444c834518a6073c0228b1d041a176c3a2884f00e237dc38c83db18961e6c7058bc70cc61c840d88f9506ba1ca41bb899f2036227454586a9096e02348478057052a038202bc871179a18dc559804900ae1ab42c3408d896e42ec7d58f951f3a3ecc7f3810918a6176c3a283cf0a7641bc625829516ba18dc62a8ab300ae008465a8cd9198e12c407f405798a6176c625808b1ad6034c56d8057013230bc0468bfc808b176c3a28c4b05be31fc25a842108a6051c022813d058204b20abcc4b05be108406a814e814b312c2f6815902ae091411f81fd1ac602945228c6317a616821a3c295054a358c2c0434581c206c45c28a81133e2dac40d812101a21e3c45083410de619441a240d1933e2e145b581211502206c62983470e060e0c1a0884f01a2296c55544c595f6126a103c91f1706081a258c07520b5108e62984b70c2e26c21b7cb870961068604e836e830704e449a416394da369458e4161982a1d5442b88ec827f174c5ea893903162c1a070c64d0a96314c2ed83c5124a025c44884e1036603846298c4b039a108c5c284e1133e314c6858163078a06cc32685d7124a025c0b08b8509c2267c6298d0b02c60f140d9864d0bae249404b8891122e247c0c18165027e12644e4897912d22464262870f10221f4c264822909f5060e0b183c50366025c5c2892500de060c38787d30341058628e870f0fa614c2070cc4d12362e5440c8d9502c224e411280e112de1524314454b933e12346398c4d02d6312a2a4c25515f9151e11282d30f8d150609c8135122914c603781a08a3b2b2c62983c511222bfc0c18bc912f2059409f88f51232272454384c594fa2b2c27083370bb6193458284c513a613f46b686791286296426080090452004c27dcc9f043d0686629895d0341060e56581cd09c2314c19b85db0c9a22443e18aff160a20dc4b486d3098a1324081813919ae2c4c6468629035a095463a8183166a0bbc47844c998a601bc1108d1f045e004c35681a0898b214c5fa44bb8d2626121b6c8b70b3e145a0b1c4bb189a206448d8215172a0584448836d00de0d143858ba7040a2fbc62584e10bea314c2ed8c4d1032246c10a8b95112208344cf884f0a62292c0b1892f133e22445668acf0bce2adc58e875503c222743548c1b14fa0b8c54e88fb0b36141a0b1c79f189a246c44880f318a6176c4c18bed05c6309445b81630b3e145c4a18200840b313440c891b042a2e544cf884f14960c5c10287910f7512ee0b58c4a8963246c427887a89330594671448d8fca2b2c2984467989a246c40c818b09310db6625836d08ce33ec2758bd1091a314a233c89104190db604b84bb08ce01bc1b68475091d0db61b684ba88cf2b2c626884f16c10f5e5e787c310c10db662584831596119c5c285df07ae01bc3f58bd105be358c25881cd06da06a411b44b198d6073c11b81a9096112ee67d8c4b09d612c65e8848d18a5129603785e316b91266626884f170e20640958d6e892f278c5a4414198a60dd444889bb06220cdc326878318ce05040f1806f189a176c3a283c5133e2af45448b85096e10e41cd842f1842125c3b983bf01760d0c20f89cf11e225bc41b449798a60cdc330839a82830b741ba806f1376078c0a0448f9986314a233cc8118a511862608a6e80e701cc61b445985c600a40a7442584f2324a211c2dd0582027413082ba883f01bc0d6823688132a243a485910ff50fae2c28c30864f2a841934343868634641f543278f8a0c9a1fecac10f5e04e44c243eb82ca2e021a1c165194d016648e8b8b0fd201620c3ca89189a0d0c0c389691ab10dce41b837287b313045f08cc886f7226c42989ba86eb2244021424d9122010a0a2c263049a222a074c4af110203a40a243738c1e08920a2c04902890dc652885d308b10d56544899f1a4d0c5e5c285e716e108162778b73040a0802188c99f14850bde46c86c085b30be467a42a98ace34aa120c225000a1512106cbe114c5082e32484b11aed08060f88ba0836b124404a840083231f24412417d84ca26fa084cf9d0211058e2a5854f060105860b1813f0d79057e3e78e0a82bb313440c8496828f160412184528213266c6b84043933e010a07fcfe707d5010e0218c4d01fe31640848d96823f2a3453f866a8213010c07f806f03c231344278c59123a2d5c3578ca30982178c4f4868c81ff010c07f8685189a213c48e8b571b2e206463987e50bce1cc41fe888481ff010c084811f0086313440c81e1123a213c177806f01fe078407d8c5281ff20fc37086eb01fe0f140d98a3b10e209a4152837d084600d208fcc4d109e24745ab8c730fca179c5668d7306a90426626884f123a2a2428e86e7171a2e4c084817d099103fe6268b87109e24745f08acb1b2234bc1ec873913b101460288c4c81d71cc42628ab30d95014640c811e8087267c4a08043150a1e0c608806f05de014465581c918a60c8c35c405180861e0c39f8051123a33843938ae713d60b9c3d040ad97e227bc13c85e71a39014648e86dd0211010e02183c90782267c52a4043808601442308bbc80a3267c02840938fda1a2a02cc8191631) (ReplayFast.packedGroup 6 0x51c1a68c5903b2099c13486ad18a50d5e0c1851b0dfd0d360a3868518b20a6c1788c4b0f0600a40f08a890b222a4c1a0413582de04d2178c2f1028e1a24625815d028e201c62942f1828e0d9c629412f825e0bc21a4c5a90c7a124c34c434598a60c9c652434198a62ef462a863f067903ae48d80431342164c62984c1096a0b5c075418998961e0c427813a8087246c44f8a8908121184021891082a312d40368150812306242e784d7007e0f1c3808091017634ac3f1865b0a2d0cbe04a8508864f02d419e42fd83c217541b58d6082f316ac5c785ad02f10bc644f899f05ce04b45bf8526808b173c26585a700da0112168c65b0c9a3182165c223065e2ee2144c3370cb6202c61782e0840f1a1405241b98f5a25f44bd40eb85c62a2437382fd01d5061e4bc86a282f705ec3ea4119972a212442689588127024c08c415798961e0c2698a8912221cc42198d5882ab312c2698b950e62061a0a3c14702ae316462981b9066e176c04e8207109e35e46be806d096a0b8c0a88c8902aa2e1c55584ed0fca068c314822301860e6a0a3cc4b0f06081c0ab8c5303722e1c62c864d066e176c009809d109e246c6bc8d7d00da12d46448cbb078a13b40a38439034604ec01c848b074908fe5c686d7105d084602081f2837306e41034209953629f4538401f9ff2007a103cc4d0392055c62c864d18a60cdc2ed83c50df6110c21f8544840b12a41a9847e803f191400f900083033fe429f8736803f35a449840198042007c00c8c4b01ae06020a3c15718b2314c17181c9096a051a100c3ad1a11017e02f8580816302c42218aa683bb010424883c503e6003c517415782ae223c6cb41bb8fde08420c1c4d113a9051e03685db0c72051a0b2c7f30b71016e440805a828b2b2c62683c1113e07245f08c1f0289055e6298c4d113e07245f08acb0272307c0a2c5db12c612d46198544827b1334314413987920b2a08fc58f1406047a09ac3c1095a2f92097c89f127904b654d84fe81ff20dc47640238046008460c403d98a600f462c8be1113e01bc5cc80a5096a176c19b80ff18a600f40928c4a81ff313448d8819177a26a410a8d97014e2e441b5865b086202d407f85dc824b2e6462c80a5066e12d45f0889f0d5e2b2c5008a03183e0b9c21888d5016a01a465280ff83522e5a070cc59113e08f2052cc5918160282046cf951906199449840578f960f6201ec03d189a35e401e8c4d170e213c48d881902ea193c09083490e162e9c381855118a6015c625804d0d760384037899f054a0234052889918961e444fd8b17151e0a2409240a58bce12ec3b385d5189a246c44c81f1040208244a18c13028a078414a836d184902360698c8700e312d42ea8b91148214dc42e8049026e07741808d670739015e02b803d1af2313202bc03d189a2e1c427891b103205d4327812106921c2c5d380e111320812022c8d30842116201ec0e104c2038401e8c4b1582314c02289af00de12d40348b9106f901160d88f9501c202946bc80711f3a37dc38c8697007a0b4402b899b07b63b8c391866306ba0e4c1e787331582314c4d7899f170a1dd444c8c7903061fd47d58b9d1a3e3ecc0228ac1133e1fd45c281830f1e25043ba8207064e1092022cfe7021201146258833041d01164a0814b1a2a3fe429f90010e82404c0468cc71f82275c0978bff02ca2b74131851f0cb60112068ca8706ad011605d8044814b03846258c53014a01a42ea806f096a2e441be40a59bee1c6407086971172312c3cd8cd300ae06c47ca803d1f5630f41ed8ee30e46198c1ae8393079e257c7058b850eea314c560889901a2267c63c81b9030626bc7f387f51d262e7473f80711a3e14ec4df80a5137a3fb48018d890e860234419820e813323444b2408da11e01bc80d8b6307c2023460a83fd163a1e4404c408da1760bc429c83cb01190296766839681331d545368a6f11da2a644a9408d80ea1d8a02bc66306ba0dda022c3c508ca2a9a01ec03d0f1e06c44cf8b8501c2226462589410582314c02284e100ae023402b803d008a01bc09c8853064a3452046c78b052a0274130826904ce00fc585866907a20ccc48c804f152a0f742d689790cb6185445d84990a92168202bc0d30089013e47c8380808b038401e878f036221b44a0899f170a2264037804f01c200f43c78c530bb6312c160886d00de04e44298745008a345462985db0c9a0cdc009848f09520e6c4408475186a012421d40458f1e21b40228c52809f1e2c14a8b7316e2247c13084a5035a013c54a83dd182622f41818753062e048437a84371395013e6298044807b267c02b803d026a1e4404f8316807b06c41a280e100de0a5462985db1f56312c5ae81a901fe00f41e680e9157100f6150899f113a2a2c80d88b90d2e37dc6258e93071206ac77187190f36382c5e38cb71dd6026444c820d21760a542ed8b5d03520a241ed86630e423e541ae872906ee160431b834700423364046908f09c201a4617812d09c207f43df804f007a0292096cac71a661ab4194408d9fce30f465a8d0f079e14ec8378f9d1f66331c3268da7011903fe62985db16ba068c0ab40d398a6327c0098ca48133199c76689da811b416c07f405798a6176c0d8899f170a038444c8139109e214c0e786f903561c0c38383830e0a1c6c02b80f10f22)) (q (ReplayFast.packedGroup 6 0x400c6c680c5027a416a051c64905da0e2a049cc4d1236206442786cf107e006c10a8119189a246c0528819042a006c049881f0fbe0ba442780f30d9e314c2ea80e1016601b435586ad031a03ac68a8b1d156e028c3544093814a314c00d809301c10296626891b1032213c367883f042a006c08c8c530bb63134036801b1236213c44880f310321b3c4cf8215172a03440538c530bb63134036801b1236213c44880f3172a20640ba86cf133e085406882ef1276250c6af81e10a0e22dc4f488890b3e22c40528b1d021d029e0f08c2505c633b405381ad153229f44588b1d14ed046648d884f112203cc4cf8b9501a234ec18b81f113f61e4458b86a9122a2a3c650809b153210ac466823917ce21ba087cc65085629f453b40a3896e028a075c06d0baa07842fd40d3846e118c0d682ef1371029e626850706020274444887f035a167c1ee89b91826215a052cc0117d1028603681e506d6191a049c4470125027662686e51061024e35580b30ee211dc10f409183462d72038c81905160aac150868f124a265202cc6851a71015e1b88b0480ab3b8c34b8c2c80a724743f7824d0a8101164298419111900fe62586e302c9006e0a3801b008a00fc4a0891b09c2316444f833b0912139a01fcc5300a6051c00d84e118b2227c3f280d509c61394626803f00aa07845f08c1f09ce015c19b83c905820aec02484b5085d015e06a82951a8501560a385990035014e00d814709c2316444f80451896139c5008a92808b051c00d84e509c62d041718344803701146bc814703c2006c06a82e30681010e1e1849a8037015c5f0889f003601c40a3805300ae011402a801b133e010c6858c5280872f84625878310322e543738caf1512010c3ff8ad50af601642a340719596119a02cc199179d015e02b8c591896011440c891b00aa006c0a383c5112235cc51d864d18ee01cc358837d04d21cc411482c90bce119a02bcc4b00a631640a08783008a055c5ca86e7195e267c544810f113624ac3ff8059044a06bc6b985f880a7014c0a3894b18a5014e029809d18a5014e0298055040a314a029c045172a312c3738891028e209c6b989490746267c54489c8808b014c0a38c4d18a60114069812480a7313402b8053028e312c544809f123a01c46298053028901c60c7859113e5015e0a382e303c2314c04e834080a7316402280d3028d011602b8053189a314c04989cd1402280c0508c0300e203445618be1028e027c02a801b0122097c12e86ad008a256c3e8409380e20984629809180e2051c04f8055003606845c287d9180d01c60a3809f00362f846648a011406052c3ba82e710120f6202bcc59189a01c40a381e100aa0b8c06a816b04ce09a402b407180a6006c3e88d7280a70154626814700a6342c6294053828e078402a80a505c6313402980d502d6099c134805680a7014c0a38c4d133e027c6258a8918a62f8400d809d170a35f408d87ff0125014e0a381e100aa313417180531896035462c816b04ce09a402bcc53096a054435688e480a701540a38c4d00a6342c629405380a6051c02a8c4d133e027c5448c1100e231640a382e3054a099c134805680e3105c0b58071013a314a038c891028e027c413894905c6051c0f08c530baa2e14036833d0ffe291c21482250736001465685951849015e62985d500da0cf435684290731014e6268147013e01544cf8c59078a187c1348267054a0b8c0f08a891822014c47286ad18a501560a380550b9e1a1462c8be1113e1a2414d801b03c2015c48d881900e21e3c40a8119109a08bc50180a70d52196c25b8c53066e263c4c6843103521ab41cc8a7b00d60a22038c1470d0a1a2402b809100aa0ab433a867f053601c2048cc5917c2227c62584d30f062a2439880eb0b2204142bd87fd11c2029a02bc14700ae314c6268685024901c662985cf068a35f40d483790985015e62681470d121a1462c809f18962a242c882ad05360784549834080ab051c103404598b20b9c097402982ea351200dc029189a006c3c78c688037314c00d811f028e0114069865b126d00a600d897f028e267c6b98891023e2b2c60f813918a60b0404f85ad0b9e234c4bf81e112960cdc4e085a10a2a146c28c8217098d006e629807117c233245018a0100ae01c45f08ac3023e00a40a38d851056224409c8d210122267c26b81e102aa00f42d682c105fa1dd468f80550ff20df468d87e7059e190c32585bd05aa006c0ca804d1312248202bcc4d0a6a015a038c179189a051c048802918b2047c0ec826704d2267c62984d915821e7c6bc806b00e105e60a38c590122076413382690b5a1efc629415598a602440a3815517c233242af80a482ab051c26b811f005231640ec826704d200fc0ae4091854e051c34280a50b9e0d5c14d88910052314c1a2894102aa051c2e788d3023e00a40f08b3501210556626891b109e205208fc14705e2312c3c1817903c20d3408f85a30baa314a08fc14705e20d344cf889118961e0c48e8d7312fe2b2c09c8c1f023e0d646b9889112fe0bc46258acb183e169c09c802906b9047e62688190f76213c0aa8ca3170e274435d893b12860d6c1b081f10ff21d6c08f893714022384435435d8f06051c2e781e115122af42c884b71526014c2a2435986b22f8466480a5028e312c2af8c5286b3) (q (ReplayFast.packedGroup 6 0x30dc2748900802b005464a8c528227269439240d795962e1c0f18d02802b001441c8c4d02ae2e1c40c905b211e3f9c7058d011cfa04cc33182e301aa257c7868ee315da0c1434b8cdb002a16dc5608c530a7e0f142a680d7000a0354171833d016a12d40368ac1107231345c381e307da287c2f18331073226a425540d788da041c08881131d9a015c6fb8ed7071e345c05b872b1f3e14ec4cd8d710e82035c343901b137a12547f68cbf16c6043c072827301c20f948438c4716da32245e140d785c6035423682cd00da20e46268b87056e22642a18581110a027406b40bd859a31345c38819058e05d460a8ac1170e206418f881f0dbe20dc5a38c8f051a1d543978284802b001417180d518a601b42ed81590cfa19cc1e2864d002a12d42a6805308da041c08885fd07fe101405e8d0482b3314c2ed800505c6035405180c9078a193419b80150a9a11b415b810702220b141bc80530aaa18040d18d12802b077c0ed82e301aa1934480801509d20cd421a88690c6605640a78379097219f42ec4159844e08ac2a94157800a20e4626815702b20f1431a88ab05c6035456b8c5300da12d44cf8b8d1786260c2f18d0482b30f1431a88ab05c60354064815702ba314c0a8822302b105761e282e301aa18d40ed81df1202005418a8a25154a106c19e8c5282b333b42f18c7882af0b8c06a80c90296314a0aad06f210e422483f9081119241cc2bc858c829b1dbc6ae82228297176c09e84b51482172a0a3c21d0fc211420a2c9990cb904960728124828328b4475413f89221002005c1331332002a09bc737092a211c3ae8b6307cd04be2e5839b0ab2068c111803915690496092838c823f03945b1811f0719049e8438273024b0f94070411f8f0a038208dc8471876038208cc3cb20f1043e569875e81ff0f6c39140f98e3e1c8a075c3db0e41039685d865e81c342ec29540dd813615aa06bc635027d034e5988c4e8087122c02140d190a208fa02bc5ef00ad03163bc835481872cec1104027804e034a039c07318b103063188c588167225c10640a9878a367a053cbed189d029607c80e4813f2e1c0c9409387922852048c675069101761b5805c80832294313400d801a0102038c17d18a501a62968c4c80330c8436840178bb60aa2005c23519a5001600280690016006c3d480e08017001400d80e10906002c4d486d518a5002e03480050016005c00d80e118a601b434380e1079a120c3ba88911582349457787f50bc62e743d7881f01a2215455b82e7163a058454c86b4802f005c00c8c52807b208c4a74017800a005c62985db066e2f2a00bc01700362e24629806d000a035c66789a9007a2e142ed8069002e31f429b819d05c60242029c3790bb62d6c0d1855680972e7c57e403d800a035c02980690f1e0b044a081c900361d5c629806d153e00141a9804b090a176c09385c11b3600f423487451385014e00b801b11220014629835300d2038406b84af04020e9c02986710cf601b42ed833705a229041d2822307520eac0d182db0ae61552029c01b01c2001406b8353090a01a427a825707c634e200bcc53002e00663c1800b000a120c034801b01ae00644a0877706f621541aa40198036281c44885db01c212bc03681ab1b5200641a986d48033014c2f38a89133e2e1450388910f06369458e8221110e356c2c487bd0dc628c407f401780e2314c3c7801b00da21b403482c1000a03842ed84f5079a120c06b84af0032308c6b58017065a352c6d180c30182330420381a9199901c6002801b01c2314c04987e5013e005c03685db00d213d40388069000a314c00b806d095e072c1718caa80e31d14038409f80da12bc06b85db079a0cb42c38d4b073611cc06183b10766030405185a1154a190431982da8127001400b80690016006c0708c5309ea01b425785db170a267c5b881cf0e8a024c038c01909061dbc210807101ba087a049c0170b0e11cc69c408b82a62e7a038c1c70352295a034c0050036038434380050036002c07083cd0906314c2ed8c4d109e193c0268b871496224406b820d1af212bc0368ab9041614dc42e836306d2056409b815d1a7602a4038862f0c66094202cc6cf02ea348a02ac97316a62bf2022c17503162eb4112400b800a006c005868301c1002e002801b18a60d9c1078b98800b00140498c53035500166298093003601b402c809f003601644cf8891000a2fc44ba89e3150218645a1882d19c212dc3c983170bce214c0228903110e0c1c49c8d9d103a0892002cc530bb6006c02c83111bee1c6404988b91d263a6c669866315da224410690bb133e423c7d5806d0d2e002c77187231732406c7f382c1039203cc171816f19da1ae4231844f035a091c002899f112231cc42781ff06de2b3456786df156e0c5c58e8b17151e0532002ce7f028632dc02a8eeb07260ebc29d8069113a029407983111bee267c4af88910d2e3b8c44e8a8b0116001476683971c1635943ab894113ee27ec47882e7062e1b641de40a595161c5c0458cd91d9a276c333817d137a1d047f680a4813f267c5c2889101a231e43d7881f1582178c5cd8b9d10aa2fdc17381611532058a034c99f0f261e44489831680b3024c6298069039a01b400d8b9909c2267c1888685013e309402c816b113a30bc1b2832915160d1a052c5db20de) (ReplayFast.packedGroup 6 0x1ab46b04025878a2e1c40c800504d2099c65c801500ea002c3f284e10c0213a43b88a5116ee171c50f89790bc62a94629833700d625a44b7802519720b1414080a502a500966758bab05ca040c3a88141198208dc1e28aa50882110c21e801d0ee6094c46f8087108200920a0c261113200540d681a304d6013c5308cca82070f145528441088610f400e82291132088436081ad198208dc3b9825311be021c4c9802599a20094665405984fe20e473e400b8326001465c8b87078a226432680151ae604845668acf12ae314c2ed83370c52309c4cf800b04f60e7c02c8b53034222b202cc00504f6314c19b8cb900ea20641e288990c9a005457e896f034222b2005ccb904ce09a46298043125e267c32682e1035a176c6138629002a04845668acf12ae35cc1e286ed170e2064130889900162ba45a98195033a01640bf86d311f223f464e8a6880b300543a88b51169a314c19b83c50c9a1d2c0ba825507e212640bb86e512da29f44e5815702f5002e6298cb900ea267c2ed8c270c5200540908acd159e255c6b983c50c9a1bb45c3881911322bf44bc896f0016040c02c8175163a05fc21b800308ca2b42005c00504ce09a46298043197201d440c8d73170e2bf44b789792102098434b8ecd1dc603e47868f95072a193417081ad0bb6309c31483371f5600540908acd159e255c0c9901b20b63f9c44c906f0bce00a467782290dbe10dc41b8e9300de1a8c163809b0bf20bd48478df715da336c1d7853b033206940a080051972098444c8015023a257c02789b3138a057c516800a82830d2c3a38a09140a1d5c0a041a59bee1c644bc8cb9133e3eac80d83c512a229cc5e98407135a1bf42328fc10cba2b7c1af839b0826007a0d0c98b10de05fc41b8a6d1b32000c54f8a38833b2d445a68ae9125e2b3c5668d29005229f412a8157009d05d600a875118a60cdc2ed8633078a226432682d701ba05d425b8a9f14720fa40318adf0735016616682c110de062c02c400b8016007a0ccc7c50f9a23c20bac5db002a1d441e2889912a203740cc840705220a7423280fd00c6054e1278580828b05141c34121800a32e403a8d7301522e1c40c8563160a25e462985db0c5215bc090827b115a0f1444c82cd0502062c07e8a6902a621d2090ccb900ea20645c38d7318a6176c314826704d2309c1e2864d0dda117c170899f0ac625e409080df0d462dc2090c89910322e1c0ba8015035a11bc4ab8c53133e2c145a68b55066e158c4bc83c50c9a04840ce817f0da623e447e8c9d14d10486002889910322e1c0ba81ad08de314c4cf856312f204ac130826904ce0054110802919de08a409083d7044a1a8c493804f16ea0bbc4a38bab0b662e8410c86bf17461544445419d83321d2c25b8a9f184229a20ccc75112a20b5c06e8d81080d065616682c11b6d064e65c826904ce314c0c7c88112b505d616682c102ea0f5a0c6c7e5099a34d205acb8d0c9a1bc404b82cd107e20646a8848d0dca1b7c05a4029934a00a20c0c58b134a0e7c014417d81e208220bccac1153e267c3d7881f136a212c3c4816b8d52035c4288b1c82cb18d467e416383c2078c2774161903207840ed8a1f07da0fcc04a8b1300ad022e0458a6882bb1de451f4159861a088a0abc93f128e31920a7c2590352052e5568cee82672b3438e400b80160d7a08fc6ad100d04460d686b8814309843ab889904d60f74027846f044a23140508886820f02742c040b5991e0f5a050c9fb197900a64ab8d54802b001406a82e31072313400a80a100522e34540899f016a1a14277827b08da0b3408340b5800a20e46268015014200a406a8a81133e0b8c05a846d059a0adc44c8067171a20645f88ac1103a315c4c041079582207462b8964816b001441c8c4d0142267c5c681e103c613ba04ccbf11582200c40e8c8f013100a6629800501aa0b8c19e80b50142005441c8c4d00521a14030846d059a04cc002883918a60b8c06a8c4d01420cf405a800d00521a14030846d0a9a041c08880c903e6003c2108319023d04ce40c8bf1170e2b0462b8735158a1a9a08fc6351889018650f833105fe2b041f64029800a314c00680d505c60cf405a80a1002a20e4626810b03e6126c000833110322fc45c38ac105fe2f544bc806107da2ddc236890f059a00a2085c1db04ce0ada06bcb8d133e12aa014cc4d0e6a0e7c01440c7989a24b40d2817506e5028662985db002a001441c8c4d05c603545c680c902a2052c40c8bf112ea27c457e89dd0c5101ee50b89068053313440c8bf115822e1c014401f84ca3e740c08fb3092a331c3ae801f023d019e47b8c9a80a7188c28a85a0802b001441c82e301aa00540f381e10d0a11b442282cd113209a40338c5300a62b5c626858b10322f845db8d1f1076280c500822909b21a9a029c005002a1a1406a884500ce186c1718c530c1a12f403681e108da0b14029814e80cf005400280d505c6079c342884504d207842368c530d5a01b42ea82c50d0a078417180d50a9a0a6425a810b01422bc427883310b4602a41d280c7190900b640f839f172a0b1c21686df07f100560028839189a055c00a8be1159604ac5658be1000a20e46268b8705c6035405988970192035c23686131b5e23f4428884b193a347c2e288b519120b7c2ef8223034601f403d802d00ce)))) (q (q (ReplayFast.packedGroup 6 0x174c492867d008200743f284e109d613a4629864d00160f140278533124a19f42ed8b87049e012c00285c70ada04c4400899f1305012e23280631892267c5b84041954a25e458185750af215bc020899f130501064008b9f130e128c50589dd1546018c1cd4025960a158c2ba85790ade25e4012843d08ca20d403180fd049e08ca012caa50bfa1bc401482bf004900ce002864d00160f140278c53066e176c00e84cd170e1f9466081a30066012c2b1897905c60102012c025131501062ed83c5056e03f402085fd1549013e33986330bd5012e171801d09d613a42e387e5170e314c2ed8337198200cc00583c5124a19cc33e85d30346010455283370bb601b425a81510b020e6c6a585948083176c01cc24f19ba1192019c99f1305009604d802480530b9425940258262261c203401f8262128c1db826c803b267c00e8c530cb2225c32682e1035a176c31480051ae60f140058015003e078434285bb0bae2e1c15b863305de0b9416a804f1596206457f80251b21007e00e8c53112e193417081ad0bb618a461383371ae60f1400a8b87159602cc23789830b8a25f400f86870cfa19cc2ff8a0b017e018c01484b712da032c1cd843d049e0eec01c4029970e2b2c5b88851000a260c40c83c5002a2ec451088010e4a00cc4b48bba803f2e1c00e8acb1306314c2ed8629184e35cc40c800b012e00a45dd87c301c6007a01cc8350a1500ce28c8561175100a60028801003a2b2c5c38c53112e176c3148d7310320f14005864d012e18ac15b82b11776364431982e5031600964bc808a803b267c00a800500160f14326861f0d0a00945668acf12ae3f9c02c8ecd01b2314c32c8aed01d63c3466d8393075e14ec7d582e10bb618a4613833700262e1c343901b211e1c3482d86730cfa12746b988190a7e41bc01483370bb62e1c1e28af9008612442e3822f07be1c0404a839f07de30ac0318423073629c42518411003a101c094897902e2012a014cf95187a00cc0ae80291bee22546478041073e1b7c16380d5000a127a014c0051e1a016476680d915da336c7d58f95187a00543438685159a2b3c4ab8fe701d60e4c1d7853b035a176c80d908f20b614fc8378a7114da05745458df7008200a429f8fe702fe27ec1418b271ff223e447e89c50e6e343c24a884716c6311c3b080e504e603841f29087193a31ea014c39f159e2b345c386730cfa20641e280150bce00a40ce8cef0dbe2bf403782c712f210dc04d8407049e11942318297118d00ce2ed84b7153e25b41f48a3917be0fd4031839b077e00e40198c5f024501067ca8fab0d2e3b8c0e482191cfa3a4c7528143070e276c65b80b71a2e3e7c4de808d1fda1d0465f849516c6311c3b080e504e603841f290872112232483989c50e224182012cc530bb618a4613864d00160f1430f8685170e1a1c3868d731032158c3e1899f003f0cdc5c383c50016193400a800513062dc44b4885110960e7c4ab8c8f0342035424f401d8f3a310200bc26904ce0842005c015004a214400b87e51596179c453800a802f00944258851170e20643268015002e229c5f88279073e2694099896b166613346c14017804a09ec5c38819000a09a465c80170ee20074629806b003e070457988ad11320b341608281020e218200fc0051972009413d88ad170e005c266881903ea158c7d58fe7000a0984766805901b22bb434b8ee301f23c3466d839304ce09a462984c51f2a0f3c29d8cb9133e1dc403583370bb6186c0c9901b09c2423c82d8601078a14fc012884b10a209ec44c864d002a0b3416082c5050239f405281110d7216041278533013a25dc00f805315a1007e83f892f1f2a0cdc4258851170e098465c889920de0e7c3128df7070e0d7c0848741092a010449f89470eb2007c4438c43106e28dc47540538f12045458e8ce501ba2ac2020ccb920de41fc660875d035a0394050838d1ff2046a00ec0170c36064c80d84e1211e133482d8601078a14fc7f380251d26212c4288b87000a0984766805901b22bb434b8ee301f23c3466d839304d2099c65c889920de00548408a5112f20074552844310ca19741af872b0a76314c2628f9512d204241cf89570e821d4424a875d01ca0e3407083e5210e311c5b188471ff22c7467280dd1499005e1e28025109621445c38819002a35cc09086050982005c62985db133e18a44be8569141625640208a68802f0094428884b024213043028d73078a2e1c40c88990c9a00545848b0512f22a942218c53133e005c4be800312de1d941ff402584ce32e444c864d002a009402988a717e2234404387e5159a2b2c56785e7005208a412a840d00a9021e029818d1132014c5f888d1002a229c0128b871032193462985db066e18a45fa856904aa04cc014405590d22f72029c0530fca2b2c0054053878a00945c3881904d2099c029861b0c0a2f8462985db0c52309c4cf856916e22eec35689790616279c66585c700b9014e0058b8709c2267c5b84025970e09a4133802500a6187430d809f1596364462981ed0935014e0128bf1002a229c5c3881904ce32e444c864d10ee1f945668acf0bce00a4114840d17ba0cd4434805300aa2bf441b89790da6148c50c89a510060d446294045859a0b040224025970e09a413380251596364462985db027a267c2888b711306) (q (ReplayFast.packedGroup 6 0x23aa011c02301e20a5c2e3820900f2236c1278aa5154e25e405d8b0303ea2c3458880468047406c00283c500b20054786802319b62bb43318145004e37dc6bd815c8047001402c86971dc603fc786839520b63eac29f8fe7075e30f429d81371fce001402c8f0d00e2343c68b8023004e3b3476b404b878a003c454404782ae23a2022c00500b21a5c77180ff1e1a0e5400585b70a7e3f9c3788ecd058a0afc06c83b915da1cb466d853b187a1cdc687884707221d74072838d01c20f948438c4716c603d480d8ffd1fda331c7d98f9d1a2e3b5c019827b1aad001e62983c5001a001c6628046800f00146298c970922003401a892f133e2e1c40c800b002a002400187e5078a011433e867302c626bc02380570096001c400817d0a51012e02b83ff080a2cfc1bf8385049e09bc0984045800a314c1e2800f0bd60114171810a808f025421a40458922171c24d8701012a106c202400f800613a462982690016000c50f826905c6003a01ac0030999009e32e886505c6054200cc0d710a2267c54f816b0f12030a007c43500d6150a001c005000609843ca801913560064005800f170e001400182610f2a20645f08bbb158236445868be1170e341c4b488511096228c00ec5c512a900660058005000609843ca8c790016000c0028261083a1e5400a85e3170e1a1c629867d04c20f14329804f05ba267c0bc816314f22b22007c005000609843ca86530016143c56b800f0006194c2878261169e1a1c339867d0016178c00282610f2a314c1e2863511562b5c16e8015171a267c683816310a2212c53c84c112fa1bdc45f850914fa353404d884b10a2130413a899f17362e7456b889712e2215c4578cb117b20e7c493893f028e220c4b0869500320892007c99f1785000e00580150b16007456b8c0b112e011400e800518a6002c56b858b171a267c0b1804b00162e3400e8c53133e058c13a80150012225c6058ad70b160f142f18b9b00061a14343867d0ce6182406b85c510a22f5c37b8bd914fa215c0ab87b111de02ec3a88757164a2a9c11086cd0a06093c4d689b715ba107c19089048007002c2c5801d15ae314c0028b8d133e178c0018b9b02c609d400a80090c6a225c60583c5004e252c0488b65001e001404884d70bc6267c0b18635112e302c1e2801504ce09a4306837d0b8e1ab4014822900d6017401a88010b4a1b6c2608046801f18b43b582b70c960bbc0078053140225845eb86f715ba2f6453e83210b3a319442b86d080a7002c44b8c0b0fee2e344cf816304ea0054004858b12ae04b442b87b111de1d441108cef01a2107c3e28a8b049e29b40498bbf0505009e005858b003a2b5c6298b8d133e2e6c0b18275002a002444b8c0b1a0e17144288bd717b2009c002880d12b60da41be8d56804f1bdc53e866d10ae055c3d888ef0ea22c94110850315ba0c84013404b96f62de442886850982012c00286851966175404884d702c618d444b8c0b078a005413382690c1a0df42e386ad005201ac02e80351002169402382f280970b8c15b404590322e1c6c88d1f0f1a269c42886d716f601144f04047837201345d4826300fa25e417789cb0f6a170a013c59d0da1000e0058163112e302c1e28015002e04fc0da81dd0096026c001876b1aea22bc33e86730b8a26d4013896119f22b7200ec00b003a1a1463c800b173625fc5c3801d0d0a2b0434380150b16267c06b892f10a2221440c85d308be2c144ab8c8f04422ce45888b0d04121d440ab88e6804f18d41e281dd09220c7403183ad008e02ac1278027010a17240b88ba8801f178c1e286351156005412d874d11f226cc3da8baf035a27a446d8abb00d6093c1118aa5001e092c1248315043e261c197404b878a06d40ee84910156018c1d6840f082a0e6a00ec01d18ed010e1178751143e243200ec075170e20640058ac1002a314c004858b078a226413382690c9a010c0c786230ba6117c13b899f125e2f3c4ab8979166e2ce402980250026037c35185f3073e1d4400e87a70dca012c3d88283127e055c0bf87c1153629d200ec8f90e5e0a0a009c92f133e2e1c004801d0f4e1b940c0804b0ea2004a004c94715420022009c0130f61014e497899f170e2e745868b1113661e9c37281810ea223ac025c8f506061f044e44045962226ca020c30310ae082453e895712d221ca019c1450cba37dc45c81ea804b07841f6401d91f21ed4009c86f1755002e6298013003a00945f1800b002a001444b88a700661f9426684e90c2204ac2b185c710322e1c4b586f1073e0112019c01d002a00944f680330d0e3022019c0251596314c32682e1003a005401289ed0016001401981e1056e08b41928c088067007400a88a718a6193417081ad004a225c23789a517c600cc00580968067158c4b58724804b1934005801d078a0094343897f170e2fc440c8133002a229c01987e5159e12744ab89a507ee2d62019c01d10323242012c00512fe2fc40088073091a171c2b186f114362faa00ec00b002a001400e87e5099a13ac27485c7004a184430186f105822e1c4ef897917c233544c588511096026c26083ff133e25f2012c0050c9a002c1e2804f18a6176c00e84cd170e206427584e90b8e1f940198533004a0074002864d00160f140278c53066e176c2668b87103213ac27485c70fca) (ReplayFast.packedGroup 6 0x640088c4d18a6007c5018a01073e2e344cf89b516f6003c16e8c95011e0074114806b098211f455f401f8006002462c8ad71816174200eca011406307426c8105034e052a007c00318b22b5c5018c4d14020e7c4cf8b8d16f62e746748b7f04ea225c605858b0182115c5f986df1afe003c6778957025a055c2268c6510ae17944778883083d003e6768024801b229439240098006316400c8c530bb6234c44b800917c627b445a85a718120092004c00318b2314c32c88970bb6234c00c8c4d0012008412d8025001a0f245018a01117e0e7c2488a8b133e00745728bc105f2255c189800f19dd007600c80090006316400683c9117e31345458a011406314c2ed88d3004200942218897003a196c49b401d866e0b844b68022801b000c62c8acb0006316444b87a48013000c62c8acb004e000c62c88970012169c18d84cf0e7500260018c5918a6176c469802713f228046268a03073e267c4da809109ae2e345bd83c9001a0cdc22d80110446018c00e85c70352060c0a782370ac20b9416a8835006e00ec1278008803b314c2ed88d30446000c62c802713f228046268a03073e267c4da80910792003444b833708b6004400e80030cb624da00ec2e10aba06b42b0846f098233bc36f801d05ca007a00ec063189a2e34032850b005600742f280311a91007e16a883502da261c00f400d8bb60b8c006402780063164565800318b2225c3d2402581aa10846be4023980a0c4a00cc00318b20064565401d989a24b4034401980063164629894b189a341c428884b09820062009cc59181a004a00cc00318b2225c3d240138026316200bc2e318a900564ff89fd133a26d2009c9f90ba100460f181e10006316446a400f81a21f143e68196801b0cdc22d88d301aa12d40a8806d019215341cd82cb044604bc1d986550c7a28f2005c74114561254830876120e642240924007821e41840728119024d000e002800310723132001c99f171a002c2c58005000e09843ca82dd000600540b182b70d0e0032003c0030016003c64c8006801f002c0018015000a2b0440c8bf1170e04cc45381810a1a1cf45f5800f03c21a14456400f914e162c5608112800f000c629800703c21a1426a80fb133e2e34540800f0002259c4e3804d00260df40ec400f98a6001c00a800b00061a140f080fb0022135400781d88027037c1b58b5e800f002c2c58003002a001c34388a7134a003606b8851187d001e62980030016005400980170022003400380db168a0762003c00d000d005e0058003002e00740018015114e002c2c5801715b226944f588e318a6004c112874d00310076409811d15b22fc45c3896b15d5006656c89eb0b16229c4d2881917e22e1c4b58b3316122c545878b1b004a243200bc00b0006005445380170b1626945408098802f314c0098003002a229c0058b470452005c06d8b4503b1005e629801300060054453800b168e08a400340138006002c00a800504ce005c008800f002600042e3401395022e3413488990b16229c4d2800f000227ac56c89671766258450f89c7106e004c54087b517560b34377886316ee2c9459089b2802708944148067059a219c1598b2116ed00465408b8d0b16229c4d288210301003e5408b8d04d222642c588a7134a0e7c5a38cef045217a40df837d168a25e441b83d5001e08944148199182e28345078282801f1d343da88d10f6601ea003c3c502ca30e42488635078a025417d841b0815000e0058005078a000c3f2800705ba09843298795011e003c30882b703c6077c50f876d000231c440c8b87004a2c1449a8b11161a228c346801c801f00140078687000619f400583c5000e09843ca80150fca0b743298c53009e035c0bc89af04f629e4564400f802a00140058003000e003c3f28653078a09846a88b8710322c1459c82dd0f2a023c629810b031e406c15b802516da2e740e48e7d00b23b3406c81e30a7a18bc1758e930b6e416c7d5804f211e14fc7f38f0d125e00cc4208d470f6e1a4476b8df70e5a336c0a1853b00223e5461e8d0f0e8212543ae80e5071a03841f29087188e2d8c65f8fed198e3ecc7ce83eb1d4a2cf410d80d5096a02e4407401180c2314a007c3c50fca0b7432982610f2a023c629804f0c6a137c26e87b9187222ac5a28a1f0b8e19f403588010572035c4cf884b1786178c53c8463060201f4552897909f2140400c80b1154e1654111827110be00dc31d88750013261c0ad4007800a002c00380030c22186c5c6899f02c60b8c15b40078006001c30085fd0012078400282e3056d002600184e9001200d45c380030fca206400385d3160a117c2fe8601000a003c7fc80110b8e0b8c085400f81aa00247ca800b006a00146298e93211e000c00385fd0bee003c5c387e51032174c582845f0c5e180482d8fab078a005437880450582299c58f80b500860e7a008c00b002a001437882c1005a02f444a827b0025003e2f080288013001c00185fd0c020044248800518a6003401a8b8700061f9400385fd0c02002c0b082e3056d001e00184e9000a003c00381e10d0a0b8c15b4007800e3e546298035125e267c5c38819001616dc00a80090b16000c3f283c5211e3a4c02586870cfa19cc0bc860701ae2f0c3fa816300823fe4428802317862db45918b2914a225a43928c8f0ea2))) (q (ReplayFast.packedGroup 6 0xb9c17180f310ba1a9405d85e316ba06b413e88eb1372230c1ba87ef11ae0bdc67a406194462b945718b2b04420b9c3f783751229017e62c87770a26214c42a82d880bb227c6268993109e2e342c180f30ef601743dd89ff0321017644f8c4d13261eec4ce8375037500160028c5080b3268c2f8400598a600146258a89189a1b9c49680470091007e6258c4d0ef22bdc3ee87db15121b9c496804718b209d45c6801f009a204c5718a0117b6174443e84fc800b001462c8c4f00da0b8c19b84b5112e100c5f080579596015a00fcc4b0ef21f64544899f003d015e62c844b0272202a02ac3c71a79014e62c8be1112e2b2c09c8c1f007e314a011c1e30392008a028c7c7044a25bc0e2404f85ca353a00fcc4b0dce24b45c9801e80832e145448ba512ea1b74056400793c6001a002c00518a500f65678da4806b312c626892d0dce2a24023873f0a420102006c1c90019001e5488bf112ea2e1440e8035150600f2002c005000e312c25a8c5115221cfc19b804e806f1de40788c4f0392176c17185a700da00da027c89717c627b45b48955078a11144054041989a264c3738b8d03d1001e0038685000a312c02089e3000e0144002804113c625d46258c5117e22a0c50380070a5e013c29783cd06ce25d45f88a9114d61b541fd8b850c4205dc3f2803c80a333840788783108a313a020c0070d0a00140288041000e33846884051800e312c07887830d0a21146274041989e314400386830036322a003cc4b000a2a44628899f000e0104503889d009e0f3431a8687115101066258c51000a001c5c2899f18fa25d4118893317e21cfc0288c4b18a200144cf804112ea2a444028c4d189e07246ab405181ee1c9c57381d3006a20444498b7903de080c42b86d2800f25d4548899f100a31345c28c7d103a08c42928bf10e7e03c43c187790efa1e643cb8317006a313c5bc8007181e05cc08b8bb313d6205c42c81bd19e62da442d874f0406074432b404f92ea2fc46258a910e7e2e14027803515fe208c4088427133a28745d286dd0831013e62586e302ce16e2026cc4d073e04ea002c00518a2312c0268a89133e02cc3a48049008900160028685078a06ca026cc4f000a2e141b383cd0d0631446258c8b095e01b43c18a89133e1ffc5448891123a24944138939097e23fa025c2e70eed00166288c4b000a313449686e71512011c024cc4d0dce24b40288589073d011e625873109ed01161e2864d007d001600283c50c9a00fe627806d05c6100c5684037948e151200fc2250e72136a003c68705c6355c15a801f1899001662880b3000a31446258037189e00fc6288c4b000a001a01bca89133e281c44e8781062d008e0f58c4c800f1a1c1718d5701de07244948050800b313c6258005000e00fc0f18d56800f009c2ad833e800b00fc0f18c511896001401f8c4b03c6355c01340059aae2a244cf8a07113a1e042f38005189a264c5c58112800b3f9c01f8f0d1f2a3b8c6fa871918a21a5c07f83951896355c503899f151222743c08e93028a198c6c78cdb079e14ec171806d0bce26bc2ad849f0112118c15780cd117207ec31b8023048a3b3473f8ed70286345c4ed8f9d021202dc6418fed007600dc80d8b6307c200fc676899f170a2de47498c4b0ab60abc33e8a89113a382c786908f12fe416c0218005000e2db48404043933e312c5448fe71f2a37d438a8309066e1194710899702d21e5c1118571139207541da834e807f314401f801b189d010600d8c4e807f00fc46a8c51007e215442984f315962f84557403f989e00a45c28c4b06220f34628891d104e2244020877701e612bc171853719e21a1c0e4899f15122dc45b98acd159e178c492877b127200fc120404198961e0c6258c5106223174020806d095e21544488827170a24745b385e7045e1cc4224828d010623dc25f8017110101064298855018a12bc4488827079a24743438d8b1152267c4928a890c6a24e401f8a4e800b28ac673876101ca09cc07083e5210e0014282905a807714fc65f40378a7e1d02003c74114561254003403595222b345678221133a2aa2019cacb0dce2a24683899f0b121d241cf4031916627fc359402f9102176c19b8bca802b128400a402d98a6291c0cd82228053312c62689230311009e54f815c804b07dc076401f971a007a011d00920161154227845d00fa1784069402185c6039c193401f933e260a00ec0d901d500664f68bfa802b11ec23c4005a10e16dc0aa400398a6000c62c8897000a110c5f08acb047a307c09c8ad0800b0014629800318b22b2c44b823d17c2307c09c89630bb607242a2401185c633c2006c2430019003e0e482e30c7204d2006c2e300bd00265c68c5916e217444258014800b267c0018c59001e2f8400487e5112e313440c8bbb0eb606dc5c387c3160a00144c18a03001a0e7c2cc81951159003e00484cb0fca31340018c59112e267c007400d98b20034007caab10a231645f08aab109623ca004c009000631645658be11b0900261718005189a002440c800318b22f845c38acb160a1f0c5dd800f036e280c1cf8897032a307c06389f9079225e40088c53066e176c1708bf50aba29740d488f30b8a15dc1148919004a171c10f895705720254024802f14221e1a007c00318b22f84565875a8013000c62c800915ae) (q (ReplayFast.packedGroup 5 0xa544198c4f0036281c4cf8a8906222e1401e82130bc62cd4005801100da12bc67685870445002e503878300960434693400198a2312c00f80130002314400f80b300e90006002800104c23144627801f0042416c0128e0b117207244cf8c4b151201b41718899014e00342c08245048e002c627806d05c6072400f800d014e176c62880050002099c1308b850042267c6258a89113203c45a087ff0666009c25a8032801716d416181fb1cfe00b4010901b1e1a3144002800104c237d438c8ecd01b22bb466d8f951fce313c749814506be04247ce86971dc6050c4ed80b719063fb401d8b63003e113c051801d072a0f3c29d800f01662e144cf8c4b1512423c60a906f188e28b451a800b008629d2016c5db00da0cdc25a854d00661b8c3f98343005a1b0a019c64d03f202ec05788ed1a7e0532013ca2d146a29ca012c0271895008600f8c511896004c0008005189e03bc2da8c4f039220cc03682e300ba1604012837c803f31446258a89003e0004022401f989a1b9c49680470091005662781c905c60a6425a806d078a099c134883301de1b5400a82bd0902034c080862f0c86110466f8c6d06560cc43b7805b0476088c040807f094d00066258a89001e00fc6268c4b18b200cc01f8c4d18a2312c49686e7189e011c00f804d0042000450f8017005d00fe6288005113208f462c8acb000a22646288be10896196c09c803e8047001444c8c51047a014a007c00f0046013a026cc511896264c626892d19ee0132027cc4b18a2004e5448a070091003e007800504ce09a465c801309aa047c6274013801e008c2708c4b000a09a41338cb90d5a075c62785d5170a004c0278c51140e267c3df80b30bce16bc054805f189600141348267002631441308a0711321de43ec875700a230541fc871300ad01463ab8c8d1ae606b44a480510e7223e43eb89b314521b1202fcced02de0b8c0368cad03fa2f1457a80cf0d46056410f4057906e33fa011cc4b151231440118c4d0dce24b402380488047003c02240138452061c118400f801e008c6288c4b133e31644fc8bfb0025008e0118005184a01dc26b8c4f03c201b42ea82e300fa141c25a833700be0e842218a528047313c6258c51004631645f0800511320b8c6568061189e008c1718cad113231645f084b5066e1dcc02b4061989a1b9c5ca8819125a2f6c04e8b4b06e625bc1698a64801f01846258c51000a2a2462c8be111322b2c34f8a030092307c2e6800f189d01866288005113208f202fc0550bb901762ed8333179500c64cf8a4318a6313c62c889f123a12bc036806118b2313c02f805d181a227c1e9803113ca) (ReplayFast.packedGroup 4 0x18a200040018c4e800300040d88c4e8003314c0028001006a3142002c00112ea31445f88009000e1dfc625891d0e7e2a4400288990d92067c143828e80133144003801b189d001e0048007001631440008c4b12fe19342668c9917f212d401b400b800a314462580011132267c0058009000a32e400a400b8e7e2a445f887a3103a125a004c00118a2001444c8c4b18b2002c6288c4b0002001c0048004801711c44cf8018801325342548c5917c6313c44c8471132227b43f28ae315ca33dc2ed8337116a324c46985530aba01dc19c89b1064611ac6a0400798a2312c000873f1522001444c8bf112ea2e1442187a3000e14944cf823100820f144fa844503861a7447c81850f321b4c1878a75102212dc0a4864d144d001e625800518a200044218cb9002a267c503800680030004002829f149200040028cb918b2314462580091512267c2c780490002001465c80228013313c0368001000a32e414f82a30526003c6288899189619dc34084af001631344c980a70bb6005c35c81ad001a004462c8c0d0a26121c3e7899d00b20022008c0110a6e03a401585870445003662785db095e00e402a802e80130be4004400b8002001465c802280030004625800f18a2313c00d8311005200c400281c9054a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008200800600000804000000000000000008000a000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008200800600000804000000000000000008000a000000810000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008200800600000804000000000000000008000a000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 85, 87, 103, 174, 183, 205, 206, 219, 229, 235, 250] 0x40008200800600000804000000000000000008000a000000810000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
