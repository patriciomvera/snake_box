import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe15c29817) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e891) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4b893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc31853) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61742d81b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x118629450))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1ca1b432863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x122894)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15224444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61bc35863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c22844e891) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc8589310)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5)) (.fork (leaf 0x16224446889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb8569236)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ca1d432845) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ae15c23817) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a432829) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c22844f891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1de37c678c7)) (.fork (leaf 0x1021842c851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb4561234)) (leaf 0x34c2d8570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1a432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4d897) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43b875) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x123896)) (leaf 0x17a2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21642b819) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19623c45883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ea1d432835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x121812)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2d84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5b036)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239462865)) (.fork (leaf 0xf61d439853) (leaf 0x13a844))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x1622b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4778b1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ae15c29817) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844f899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x18620c21803)) (.fork (leaf 0x16e27c4b817) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f23c)) (leaf 0x17a2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2444788b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb255d2b8)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ca19431845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d632c5586b)) (.fork (leaf 0xee19c2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c336)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21642b849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c678c7)) (.fork (leaf 0x16629c51883) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635469893)) (.fork (leaf 0xe619431843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13e25c0f817)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc32835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xca58d240)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1742681d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4e01c)) (.fork (leaf 0x1a62cc49883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xbe15c27847)) (.fork (leaf 0x17e27c4b81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12781e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822844e899) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1341680d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19631461883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023fc60881)) (.fork (leaf 0x12223c46889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1b432825) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e434859) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd5da4246)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2444688b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c728e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219431825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0xf21dc33857) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xce595242)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d232462889)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da39452865)) (.fork (leaf 0xf61dc39853) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x17a2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdc5b1360)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45a899)) (.fork (leaf 0xae14c23817) (leaf 0x12689c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844f89d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec39863) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e88c)) (leaf 0x1622b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2d853) (leaf 0x129822))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x10e18d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023846f8a1)) (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb155b2b4)) (leaf 0x10e1a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0xee1cc2b837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd159b244)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21642b819) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d61ec35863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xd619431823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x120890)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742d81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x16625c49883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c437851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb956b236)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca19422825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14622c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822844f821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6384f)) (.fork (leaf 0x10218428821) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x10d18f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b897)) (.fork (leaf 0xd219422825) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2844f897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43b859) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x104159) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac3282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xda1a432863) (leaf 0x130830))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d232463889)) (.fork (leaf 0xc217c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x79072)) (.fork (leaf 0x1aa2744c895) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d80a)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ce1a433827) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4748b1)) (.fork (leaf 0xf61cc3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdbdb035e)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xee15c23817) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e879) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21c434865) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4c821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c6584b)) (.fork (leaf 0x1be17c2781f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61cc31853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc3d802fe)) (leaf 0x1da2f45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10d1bf)) (.fork (leaf 0xf616c2984b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x110a1f)) (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb355f2bc)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1a432825) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21642b819) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13623445883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1be36c678cb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x105139) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcb58f240)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10315d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x5602c)) (.fork (leaf 0x16a2744a893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1d439863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbc5712e0)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23646b899)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee19c2b847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x141852))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18628c41803) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d84d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c470881)) (.fork (leaf 0x16224447889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ca1b432845) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e42c839) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b61742d84b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69893)) (.fork (leaf 0xda19431845) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1dc39857) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcf597242)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4c897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc31833) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc05792f0)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd219c32863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdcdb2362)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45a899)) (.fork (leaf 0xee15c29847) (leaf 0x12681c))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd219c32849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f89d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0xbe15c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc31833) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1da2c45688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xbe16c2981b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb0d5a2b2)) (leaf 0x3483905a0a814a28842024)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea19431845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xea1941a825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de3ac5586b)) (.fork (leaf 0xee1cc33837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd0d9a244)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 2 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21642b849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19224444809) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x14227448821) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xd619431843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d439835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde14427847) (leaf 0x120810)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x85)) (.fork (leaf 0x16625449883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c437869) (leaf 0x139842))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ca1d432825) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c48821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0x1b616c2981b) (leaf 0x12a824))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x1101a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ca1d434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43b869) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd45a1246)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15626c45883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23a473869)) (.fork (leaf 0xf21dc39867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x121892)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a232463889)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043f879) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844f899) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe17c2781f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12222408809)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61ec39833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc357f2fc)) (leaf 0x15a2944682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x10ea1b)) (.fork (leaf 0x19e2444788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d639c728e3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca19431825) (leaf 0x131832))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x620bc1682b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd259d338)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1662ac51883) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469853)) (.fork (leaf 0xe619431823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xee15c1b817)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d439865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcad8e240)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4f01e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18624c41803) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c22844e899) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be33c4784f)) (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e2744d81b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f460881)) (.fork (leaf 0x14224447889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x1ca1d436865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e434839) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b61742d853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1a432863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744d895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21dc2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xced96242)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d234464889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a815) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbfd782ee)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ae15c29847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3783f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1da2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x10f18d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x2023846c8a1)) (.fork (leaf 0xe21bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb1d5c2b6)) (leaf 0x16e2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xca18c22825) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd1d9c244)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21842c857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc9d8c240)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce324638c3)) (.fork (leaf 0xc21742681d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x87)) (.fork (leaf 0x16626c49883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb9d6c236)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19426845)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18622c41803) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1c22844f821) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18e31461883)) (.fork (leaf 0x1b616c2581b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x11018f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb5d64234)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1ca1a432825) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4b81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43a859) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd55a3246)) (leaf 0x1ee2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x105159) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a2444688b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xd219431845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcdd94242)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da39462865)) (.fork (leaf 0xf61dc39863) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d88a)) (leaf 0x1da2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235464859)) (.fork (leaf 0xce18c23827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdc5b124a)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x110619430))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822844f891) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021842e821) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1b22844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de39c63867)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc4581300)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b616c2984b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13e23c4580f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11a804)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x106a0b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x123816)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45689d)) (.fork (leaf 0x1b21e42c857) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15623445883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0xe619c31823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4581b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10c15d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x5702e)) (.fork (leaf 0x1aa2744a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3a472865)) (.fork (leaf 0xf61d439863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbcd722e2)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12589a)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61bc35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822844e891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c460881)) (.fork (leaf 0x14224446889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d639c718c3)) (.fork (leaf 0x10c16f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb7d68236)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ca1b432825) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2844f81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2744680d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738e3)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235469895)) (.fork (leaf 0xda19431825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xda19416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1dc39837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x122814)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61dc39863) (leaf 0x126645274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x1622b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c4e899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021f42e83d) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdd5b324a)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c40b98280895329a4172808b01f9128615987330eca1cb224dc22305b112560fb8a6e8927280c53a449192ca259c14f448f8d9229a2245c8e30915123648f891b1501122e47382aa89131b34534447382360474154446d88c229a2127ca73119a093c467444f88fe123444e8912888f0f0c1e482a888733ca479c435f86be35ba210c35f1ad9104e1af8d6a881f0d7c6b4440d86be359a182c30518f910261828c7a880b0c1463c4401860a31da1ffc30518e90c8e1918c6e87fb0c8c63643fb864631aa1fac32318d10fc61918c66864f0c9c62843ef864e313a1f6c32718990fae1938c4a87d30c9c62443e7801631021f0c33517d10f6e19a8be687a30cd45f243cf866a2f8a1d9c325178d0cb61968bb687630cb45da432f865e2ea219dc32f174d0c865cc833b06422e2a1d7c33b170d0eb653187428753299c32843a794c61902048ca61012101165308044874b243c5968912874321c44ca438994d602941b5c48302190da61f1829286cf152c1b2c35507690d8e0888a6a86c336141ab8d8686bf358c0008d6486bb07cc537435b94d60434019811286b30164537434d92d225ac14f4347872e01841cf433794da1e64586879686632efc5e083298cf629ca054c689015229c2193cc450566311a191cc6318ca060653781810e9e29c218ecc531582315218dcc7f19020c4e0da8a6e860b31c416f8c72821330c46178c0315723012083cc19020e306a005c00b1856306460d821b00160ccc19a8c2b02122f645f48bfb00160cd41928c2b021230b46088c13180630145fb8be7068e2f5a10dcbed156a2fba084cc1b18322f3c5548bd080170d34084833517d60ccc5ee8331179a0cb45de821b06260c6c18e8323060a002c79b8f351699002e0058b5a860b0c145b44323864e2dca18ec32317010c6e18e8b9086270c4c5d0421b86522eba084c33506660c94196832f17fe30045f68bef17d22f645ed8bcf17a22f245db8ba902120c8418d8b8917162e145bc821b16ed04265cc8b93172a042419b434d866a0ccc1928c15182e300c602834517f62fa45ed8347978e2efc5518bc0868b30146018bed15622fba19dc33b16ea0ab45bb433b86362de219bc6e314d50cd65ef82bd17c10cce192833117950c961998335064a0c8418d8b9b173a2e545c48b8b170a2de410a8b76866b0cbc5d54333865a2ee2198c331065e0ca45d64331865a2eea197cba300062e92196cbb1055e2eca194c313064a2e7a189c31d06262e3a18ec323063a2dfa191c32706462dc2193c32706523cd47998b4a8653002c5ac4327860a2d9a192c31306422e32189c31d06262df218ec323063a2dba191c323064a3ccc7988b48864b002c5ab4323860a2d92190c31306362dea189c31d06262db218ec31d06423cc47978b468643002c5aa431d860a2d8a18dc31316d60c6c18e8f2d1e562d0a18ec00b16a10c6e1828b5e86270c4c18d8f2f1e5a2d1218dc00b16a50c4e5b0830594ca2d72005ca61169d00260048b0b00150c0e0048b0900150c060048b0700150bd60048b0500150bb60048afb0015001e0048ae5001500160028a91000d0b7e0028a8f000d0af60028a8d000d000e0028a8b000d00060008a8900050ace0008a8700050abe0008a8500050ab60008a8300050aae5338a6314f90aa65328a6114f50a7e5318a6714f10a4e5308a6514ed0a3e0058a5d001109d6529800a84e7293c0054267948a002a12cc9f50015095e4f8800a84a7250c005425190f2001a127c877000d093642c8002848b215c00142438eba001a120c75b000d08fe3ac800684771cac00142358e52000a119c68f000d08be33380028453197c00342218cba001a10fc659000d08763198002843718b400142158c56000a106c0070c5200120fcc0070c4600120f8c0030c3a00020f6c0030c3600020eec0030c3200020e4c0030c2e00020e3c0030c2a00020e1c0030c2600020d5c0090c22002a0cac0090c1e002a0c9c0090c1a002a0c8c0090c16002a0c7c603001106362ec80088317175c00441898baa00220c3c567001106162b280088307158c004417d892a00220adc49300110566248800882ab123c004415386d600120a8c3690009053e1b38004829b0d94002414b86c600120a4c361000905161af800482870d74002414186b6001209bc359000904c619b8000825f0cd4000412d86660002085c331000103de197800081eb0cb400040f3832a0012078c193000903b60c88004819f063c00240c7831a001205ec189000902ee0c380048173061400240b78306001205ac155000102ce0a980008163054400040af829e0002056c14d000102ae0a48000810702f400240818176001203fc0b9000901f605b800480f702d400240798166001203bc0b1000901ce057800480e302b4002406f81560012036c083000101ae03f800080d301dc000406780e60012032c0710009018e037800480c301b4002405f80d6001202ec0690009012e033800480730194002403380c60012016c061000900ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19ee1598156892f0bb424b4677855e021207cc0f914d103ee07d8a6881ff03fc5344673855a00ba1b6c00506d919c616f819683eb07d453741d583aa29b2336c1cf14d901d600180748397072c53641d383a629b2335c2b30e5909ee13d8a7084fb09f4538427984f229c2195c007065509fe13f8a708cd31e4c536466786062942332c9ff14e9198e0048a568cc327ec53a465f940a29d232eca0114e9196e4fe8a74821f043c535410d821a29aa32cc6f914d5194e157866a8c671bf453543ed8de629aa197c0090c11086e1f6821b187230ec6188c2f021218cc10d8c39021230bc6188c3b0e0e29ac60d8c1f18120cbc5f680df17dd18ce534812114d6306460f8c09065e0f465f686b517dd086e31983d11836306410d83d1183219643198653065e302c5f883cf0bfe0cc41d8833b0c360ebc5c18a97170919661e88c190c6629a46028c090ca60cba10dcc031812086c197465397da03245f741cd839a29b2328c9210d4a0e92325ca75146e1f1c2ee40d781b6035c149464994de05cc10081fc812329a419480908c8b29ac18c80530219190e25282928c8300242f786088227044c5354639876a0ee41a4863780ca0aa230dc61b172d0f461e88c228b13162477e46358b123bea319c3d118490cc61988bc28bff17fc5e9463193ca274a317ca71014a0c6413b462d84c22b0c132462b84ca2b0c13046299dae27b476c462582d21892313c16909ce189607982628c47375c1e58dd88c43341c3f98d088c3f38a44748e2a8c3b243c12685a687cf0d6c15443db872e05241cc43d39a920c3c6a343b39a2a345c6838d0919f62b84679434591e62a0219ac39f152a0e6a0fdc1fb14dd0cce2468912820329a40808a9501f90c9e2e48276864b154c0cf852e862f1d943b5829e861f0c3c18b8a71109229aa191c76d0ede0a7a18ec2ad0c690c1645488a5053d045e5358363154e045a083cdd707a63762082c91116622432005c31d0c3a0c14191832d18c20c9c1ed83b300160c941998335188230bc6218bed068a04145f78bed186230bc5df8bc101ca1aec5344105978e2f6c0838bef17da30c46178bcf17a204143688a6a820f2fa45eb8be717fa30440838c2687670ecc5fb83e7021230321edc3e702120f6c6088c290016310a30ec31b19150c7664f8c9d0c3a323418e8c8e8c3b0cb462e83fd08120fbe18d8c88865b0fbc30e83d118520cb41ed8c128c3b30fc1e88c231832306c61e8c31157630ba1e8c32d181e30341a2832f86422fca196c32107662fe2190c3d10c3a187c196832f0c360c8230fc331178918762ff8bd48c3729bc5ca805b172518666aa80071aad185e6c980051b2918566d0888d1b45184e73184851cc9184676685411d9d16262c48a748c1f3c641818f1a87c33c840048f2287b70ecc5fe83e10bfe0ccc5ec43b387b6183c19883b28c1f17fc5eb4331977e0cc4534808f1781183614482610c170234539892114d109de13b8a708c0f1264258460594ea13e4301c4d113f517fe5e780a717a117f66178c310e461c7415542e99a620ba469941f794ea280c50288bb09f107ce53781f3017207da2fbc2bd055117d653a88a70b8117ae00083770bd517ce4f089cc8bd70cf419c458393a62cbc4e6446394d2118c2c1848e8bd31a5431d863487bb1b4c24743d787ba0f5c154417794e217240bb85e394e2168c2f0c09d055105de53881770b49177e7148e2b11f229ca2eeca7513f62ccc501436987be0da2140c28114e1176e041807d04bd176653a8a350baf25744fd4143882a050c20d45d594d60d641b545d392aa255c14f45d18f2a29b22e2c7010555170e11282270525170650a894d140916fe3658a688b7b29b40b2820103a5040e23982a90076040a2dbc227010916d64408887053d140e2818505055116ce06580cd052516ae24283be8b53111c1cc45a7919a29ca2d2c28704fd168e13b827d0176168614482a88b3f3ac44d58eb28b3b23dc47d82aa8b37111c1de459992c6272a2cbc25f1542098a2cac92f12762a022c9c7250e4e2a022c8c7a50f522a022c7ca6f0ad2154c29d83b503e605042c6c0b90551134645e84d08b173bfc2e68f008b133bdc77c8a1b14e5161e3fd87f5150116164b0895f053d160e33a8a728b0332ec668457f9a0e0a34684457d8e061c142b24115822a29aa2bdc867055515e62d682628aef1c0c3ce88548aeb15541dd45739dc20bd4771457195b60b42088ceb11d6626d44db82aa815329ac5528110814f029c0548a6a8adf37ec708456d9ce20bb473945679e06159a2b5ca6b062204422b4c553077114362868f0c8acf14347854565946228a4540456385a62b5c167456194d2209434b86c68abf257451b874b13291576518884514ad08fe5368795047e1e4a2a6c54d14d9155e3b489d28aa31a4c335454d848609043c845478aa60eea2a2c6a5122514ee53785530929141e75885071d65143678383011e11142e3e787cd053d13ee24889fa89c722e427144f98f961f2414f44dd89ba29a2279c76913a5138e45b829e83fb07f453744dd8d8a2c5436144d99072126a26bc8bd0f961a7c33544d5916624d448b44d394e21f1c51b87dc89a322ec14f44cf8f8e29d225dc3010bbd12e618882d889670dd41b78292896313a427880cf0a060aa2257ca750f7e12b650c89fc8957) (ReplayFast.packedGroup 6 0x38aa3c9c16b09dd1a4e4f786928f230e1c1c08292846f08dc11c82928a0308ac116829289ff35c41a08d728273140427f4133986230bc099813905511e2e535831102191e267108e36810f021c33b478583660b3a3bfc9db13c22a023bdc31713991de67548eb88ee71b4c309850d0c6a0fbc2b3840889ff13fc53f477199ca33ea3b3c53506491d86534867910621a323afc33d05251d76317846d0eb706044ca446d94e217240bf862e88c711b423086ff08c51d6613d8ac504f9172e2e586608cdb29b43368abf03a904f60dc81bb06d104ee09e813b14fd0f76534866f07ba15423abca71050e05cc398475586160b6a3a9c49f093a0a4a3a8c15f033219ea3a7c39915ce0e723a4ca710512027413d471f81ae1c7a3a3ca690cea1bfc24747458d6229a449086750dfe20942474743903e1d063b488168e5f253c39742fd85fa29fa36bc0d10dad1cf602f806301fd1cee2e686608e730b94068822305b51cde4d389a905550ca61948a688e6b29b4102803d039d1cc6538827f15560a02397c8630d75190e25186428e5b28dc538472b82ce074a394c1790cf51c9e536853f02d61c8e0e58acb03991c86100820505511c7e23d845a8daf0c2c175819b05b516de04585b68da329d450a89530cb51b3e01a81b70ce51b364ac895b053d1b2e445890c8d93248c53946c79c7238746ff8e0886c30d8470f46c39c0a387a360ce051c311afe6ee8df28c2b36cc6e3440d881a185235ecd0d1a41195e6868d2687e30fc467b461b99c233da308cce119f90c6e18d8cd0805f00bc656460f992632b22ffc02f194d0fd66498ca687a70ec43688e3087630d843678e1a86c30d843668e0686c30d843658df486c30d843648dde86c30d843638dc886c30d841d883f507a635e21b0c3611b690ec62fd83b10d8634e22fdc5cf0d82348a2e7c3ff0d7e343a1ffc3f10d7a33e21f8c3f10c36338a1f8c31b0c22334a18dc05507fe32f202ac02f07e232a2017c3e906363252007c00f001a0ab402a84b3005d15de41780070aed16265268656863f292c3a24047863e011a21bc5cf086d10d62fd843486430c8436b433b8642307c19d860f186d0fa619083e90bfe30822b9c5730b111b4e36985888e3b3abc75f471b9d5a3afa38cceaf1d791c467568ebc8e1f3a3474f470b9d1a3a72384ce4f08251bf67138e3c8df7389471e46f99c4e38ea37bce251c751bd66fd8e128de7374c6f446ef9baa37a2376cdd51bd51bae2028dbe8c2f185c6df435f9a5a0d7a374cd2f06bd1b1669786c48dcf341468c46e59a063462371cd051a351b8666c8cec8dbf336c677400b8016332236cc00b198d1b5e60f83e886431b5c1908bf48daf2fc460543e19e220f82204cf0f07c10ff67888f1487df3c3c78a421b843632c21d7c21b195d002e10d800b19650cb61d78c9684371b5c1f7840907fa086c1968c5e8daf0ebc64d46d5875e32621f0cf1307c11436782850c8b133bcc2c446359dde18d22b9cecb0ae51b4e764857288433b1c21046139d8a1082209ce610825103e72f840e8adb39742b686131cd515b62b68e788da3385c367ce030d9b37c4365cddb0d933714363c3611b6110166c084048c2f360c20244019afe10021fdcd7b07f518566bb83f486c30f4c30a86171aea0d846c446178c2e365a30ac6151b490d7e6a1835e8d8b35141af43eb9a820faa30ccd3f07d50f3e69d83ce881b34dc1d843d38d86103430c8d3507a6352a30cc6191ab11b0e68f86c19a161afe67a86bd99be186e667861199720ffe65283f1863632421f4cc3506750c6e307831b07fe0fc462b8c3307d10c6e18d8c828c1f30742ffcbf1180d0cc65c2833088732e0c19843e188720f843078f1e87c30f847934439887217fc3078f1c8bff0f8479245738ae63b7c3088ed48ae715cc774442188423b743088ed2884315cc77344138826184c73744138ada39f2207c40f0c2639b2207c56d1cf51016202840f06c23642207c6171b3d101630a8dac8803100420283611b1d101630b8d9c880318546d543fb87f610041b08d8c8803185c6cd43fb8c2a36a21fac3f507f60d846c543fb8c2e36621fac6151b4d0d7e1af83f507a6354a1fac6191ac10fae21083eb07a635421f5c6191abd0f3e20983cf07a6353a1e7c6191ab90ec620783b107a635321d8c6191ab50ebe1d784050436316c1fd43af8636321a19dc33b08020fd41f58c5886770c6c6424331879e17fc19883b106760ebc30d463f8c7e0104534464d9caa394c4918a728bd30c5c2da829f0c9a17a22d1c5a314e1055e15981af02f2055a2efc2e302d6098a1a2ce291c56177c1a246bb800221fc436885c810b0abc045808481830abc060809f01091aa615685e88d430abc05180848b6f0abc2db45c18b8229d22d2ca7102e6169219cc001067a127419c469d856606b40bd81568d27002452b4551855e154226cc82509b1135e15784d68abb00242ae469193b627944e8460985ca126a2f6c41b15da10722a7c54f001211f42f68608891329a43638b11091114164878b1b122d07461688acf05a9065e16f850502ea08040b38196839f29b40e78abd03a102a60548114817f0af405f468f800e2152300c00110b90bd617a89f686070c0c30040fd81fa29a2346c6c514d11a2e3638a688d132344539468380020ce233fc8cf14e5))) (q (ReplayFast.packedGroup 6 0xaaa4b2ce4b081d12be53a896b095d25860d8895f80ae19ca4adc2e705ba29fa4acca751116255e1a6866092ab038c14949518c7e0e5a4a7c5dd1293257453a494794e20c2c0bc8280928b20041cf4943944a199a130c2e504c11ec607086768e9b07740e387b10e99250606a80d905250456535811315360452326c64d0e15016e02d8a6e9277248453949379242244a037c06f00e6098249aca69011a0402499ce33125f2144723856c8eb3008400c8a710b4202643ac492d996a164465b4219996a086465b4125824a1c1c535456b94d601642b5492b8eb229c2494c07d0106098203cc07900fe0982493c021003229c418685a2922b29a42478b0d0b7d244642088169217248453949078042007c6188c2f02660494534881f14d52416441893d1219174e2e988630c0123f66eb8af31bb123e64558a7291eb167c75286b99d1e3a5235bc059021d176e0a785db0551161635c86b70b0923c649e88ef92422462353ca6d03aa2a640e94121942a29ca064c0c90d4e2fbc0848c1b1832207c0628c0307d103265348c0501922fbc09048ed94d60c3408943a193d60e82475ce290f3e23a60a782a880f7097403d826291cf29c4678862111cb33ec68848e394d2301409048e1810217b246ec20503ad236e48b8b1912191f7e50c87de91b30d3444486008b430a1c2d048b581a2208a458c8b1116a0a7a1d9cd17076633c467d436786e60d9a46bc2d7155e0b3a11ec23d0cc123561dd8ae90771234e51a85c091a329c4186828b0b76029413e48cf81b219ca466c7ad0f2a0aaa460c8a7117f248448748b7885e12ea454c5330b51227e050867690f3145415489b510f1119e2338a7e911f213c74c41a594da0694447489b8692107a44cc39f073618fc364868c8b1f0434556810e8833106c57484188a7701642b4432994de163c53780510aa60ee4033853a811f023c194488f94da14dc447489792260e942d54895800610ac1544891888e0e7a447c03f039916a61b985a890fb00ec07f487b82c6097243cc003055521de437860090eb0bdc12e458f80b2163a439c90d0d962224285472d80760aa2055c0ab02ae1cb21b1c36300e20432064c0c90d6a29aa434ca370cc1219607c807901f5218624180a50829171637f85c490bb29d451b81f690b70974063826090b3220c3f04857867e139a42aca6d02d6214e01b81a7039913ee53a8a3709f5048608483e9024230623f0c93d0d6224323b9c2df05551c265398a190fc10cb621c8ca314de29b46478209065a32ac65f46298c521dca326c64d0e1115b6326856c8dab10e436a440d89fe10321fdc4ff07f5100627f84008dd713fc37543af88720eba3f7c439065900be1988439005d086e21c821a87e310e419883f087ff10e419883fe87630cc427f8439076117fe19884390bfd17ee21c83310bf5173e19884390b9e348218dc43906620c6a02ac439066201521f4c43906620fa2084c43906620422370c00b0dc11b7e00586de86c310e427f833106c11b4e31486d28ae718a42b944218c521082309c6290c251c3e3f7870e8e171fbc385440f8c9a103a209c64d1ca2104a428c7ef1d11213e3f78e8a909b0c34304484b8d5622f44864849839a017c0e94845835a06c4149484385ae2adc16c41b9837206ec14944dd94da14fc0e6803f0086137241ac57f1a29125e400849714fd20b645688af053d1fb6536803f05ee1c9a3efc9210fbd1b1668382a71a1110b6212842d14fd185e1e4803b07390fae27f864d0fde18a45388cf30afe186c68886571a560fac36284010c2e36ec3798dcf0ade379437b8df90e1238343858e210e2238dc3698e4b0a1a103c3f68e8b0ace3a6431a8ea91d72184a415ca750f8e28e433045cb8b9617243e38a7090470b940e8481f98621c1c617481994e217240bf8278902306cc407c30b05ad203618680c505a9201e198843919460c6a402c9210d46243a401c9530cbd20061e283c714fd1ffe49a89188697111c1a583be81ff29a407d8aa101fd0996046828904c91fee0b5803f0a7e075a3fcc7b50f7629c411e87f786160b623f9c6231bc91e9665a82090f4a29b23f5c6231bc11c763148eab0f7a1c742b9861304b3143431a85670fd9095e12b825913391b66242893d0769002e21c86d90fe632843f887eb00151fce1d7800a8fe3082464647ef9cfe258c740443998a605b462a43318fde0cc431f84388fdf29b421c804306611fb678b83e08fd70cb410d46818d561a0432947e98a9614ba395c2010e5515d61aa85748fcf28dc4ae8a06824330c40908c2e81a7034c068890e8fcb1aac356829e8e9b0a7c2c2874d09411f8e3818705150119f653586ff0cfa18ca3f0ca7306821f7e33c85a68ebf29b429f8a6d02d61c9c27480370ebd1f7634085508d2728cc34947db83661f5e18885628fab29bc02b8a6f0aaa05fc0d8835c8fa70d4434147d1925629ca3e2c0370ce5021e04b80868f8728dc78043cd879a0aa23c2c30b0f091ef675c8ebb0a0e3a8475247b990be18023d9c5af0605085e65a8217196d1eb668387fd1a110cee660832199460fd2084c32102120cea3d5cde10f4736dc6e547a1996a1e8465b40fd81fa017407c4209996a082465b479f9c5210c4715479d9d2a3a923cdc3ef08111e6667d879799ba33923cacd070ffe34222cece290b3a) (q (ReplayFast.packedGroup 6 0x1b2110c92f024338cc71a861f1c2a1b02036c06d0f8e08c476085250a520bfc16882e514d21a642218a6a80db118c76085270a4208841ab886d047e118c110886d06ae04840988ec10a4a149c2908529094a01b211fca6b09060ed402c8a6e80db1f1c118806d05a20b94534823f076a090402b8a6e848315ec1b4893b0a0908fe2bd848515ea236a036c57b00da0f2c35a8293004e24141da4221844215ec487899114e50886090857b1d82129c2318601068208843e38231164a149428d852904ae29a411f84991d8108fe11f831f0e96157c4cc89bb138626a412189b70482213c1288336863f3b042928a6f135608c40988a731d8214a4292825714d229ac2e284a50d6a158c168830f05f60b8c33e848912ce29b2128c5b102d6139a11fc85f14e508863e38ec10a4a1b6c11087db14dd0886760849914d63b0429487c70462149436d82d105f61ed42b1830f094e04842bd8463088a180402d86af04ae29a434a8a6d03922c943e4852706761294110863f0ce60da2110c221132a267c2af87d904a2171432c88ff0d15088602d8ec11376270c4f585d10cd208fc110816d07520eb418f86548db73b0409086af0262129435a454d84c601ec0768446888b0d5c02d86af02423b042938521088a0ed42bd88930a9a2462357c57b121e264453946958af61f1c1188ec10a4a14a417189a114d61a5476085290a4a1f1c11882e302420b4409884a50d691a56282899114e5193e021831c8bd30d641ae44639d82048427c82ad08c601b4321457b914e29ca231c463114e29ca231ca6f08c61f1c760852509f20ab409087db14d612941b485050a9b26445394463911613e2221c7db14dd0f2e2428443134a0bfc0828a7282433b044d1812101c2038c321433b83920bd453942e988be29fa090cec10a5214943e382311346095c09085270a420ba43e38ec10a5208c429282d105c629b417d89a304ae048453487cb0f92149c28d8521094e072436d8a6b1112134434c847908b621743648919127a16ac1ab88d9068229cc465889885d30ba43e3823105a20b8c536825714d213e431d82ad0f960c5c3e486950bd2235432789a506390ba653587db14dd095e17280d105a104864d1812101c63b04070864282431f1c76085290462149416882e314da0bec2b1830f14d21abc36d8a6b09f2268c59287c90a4e129c4d284d10d3207dc23c845b0d92048448c89db13c224c449f846314e6282c3bf87e30912245431e878311961a3c30087f50af5048676084a70a52149435784f90db629ac3e3823105a20bec3da82e3134a1f242688a69132e2c943e589a303ee3bac34c82e91a3a337466586e10e1e1b541e88c191806207c017821b19ae33a4371835f191a0cec66a8ce51a020ecc69486190802201c3088ded0f861b2448c8939127e24f470a8dc302423a3c23183cb0792188c6d78a731bfe1bcc41c8a11141615bc6e78de51bf2383471086fd04ae219c42f88d884af3a8453683d1199629a440f8c03191a201c76085290a4a0b4417d8d1d094e095c31e88cd0556044468882df0f42349447583cf1c6e36dc1fd8dcb0e2237846fb8e091c3a38cc207888f1d523ae42b9850d0f36159c31a84211d6a3a9474a84050d821afc30a840d0d7a186c1ff8cf10f0a328212bca690d1617143f1874b0a9a279412b42f5905a174a12bc25705e9265e24c8ec08db7268c3e38ec10a4a03743ed8a6e8d5f1f1c1188ec10a4a14a4357869514d6268417286a314d11abe4458a6f134629cc76085250f8e26ac5358231116a29a41568529114e248448c86af14d20ab476085250a521dac31d831d0db6122417d82d101c2190a357ca6d05c60b4407086428d2b1a54357899714d126d653486750dfe16fa4d8c8a70ef526ae06e87da93471f1c1188ec10a4a268c5358a6f1356208c53489a50d32230453949ad916624e448649ab85fe26944d5890f14e626463e38921132229a24d5c8a714e5269e68382a31a112696444888b09f1268e3e38ec10a4a29bc3ed80d501b2190a4d0c2d115660b5a4c8c2311d8214942948991132f0b9416849919d82032c06686428ef7285442746e793be1dea371c6e70dc6341c6848cff19e62b846784987911627324c2c011002e0da41a784790829213e53a865b164a197a3fbc1b30fed1a760b1869c8e1f29ac60c83d102111c2e535836908f6050c1f3441388261c3a1fdc4130e150f3e1e783fa875f0ebc661421b84363312387c84f0e1d25564278e9a880b15b47178e488803100427f84051b8121462008dbc907310046dd456d8ada2142207ce4d081d1ad607089548ab7156c537469b81be1a6c53542ff81be1ad453542fb85f629b417f883914d11ace06f86b314d5174e0f685d292ff07c44b485b50682180243cca75046221a2401c5f905ca03440d98754816311e4242848312f629aa055c0b101551cae3958a6c8ff7200c53a47b785ee1fea367ca75142a25344fe437f86fe1b3a3a6c1f10e991d8e28b8878847308e407083e30d410d4e24e83df06a617aa399c7b70e661d8c335472f914a1cba19dc60f06751e963d28cb68c1f1b5430744d78cde1a1426b497b92421a6448949799116222414f4977946a197a35bca6b06221ada4bac53d0a7229fa4b9ca190cb925c63dd865a92df285453a496d84b605ac53649678c7a) (ReplayFast.packedGroup 6 0xd342ee4a4b9106275a524c7570bc5291e514865e90f3154c537467b844621e4538442582c619ea091c979118102fe04d8123084a02fa493c09b14e21cec49348678c7a1c0424447b990ce1ee2522c28b050a2912120c7c7048129161748a1e845308a42474a438286168a3d5cdc31b5e188c3d54a3d92421a32342c68507950e4e1c981ce8843108412c48118446204244ac79f055210ae714842b1c551fae6e18db91b961faa3ffc89d0ffd16562ca89188b3b38a4715879f112a16723eec66f0fb928ee2e685c0945f1b6c39842f58f9a1f3c2da850b10da0bd24e8c2fb104a27fa153cd07054e34224d9c9791272246215ec2bd055526be0b583308317220c45f40498316107a018c0310091109e71484271c55201e4d789b3150118d601b867307560e6a2c5c7070655159e31a8566894f227449c897a866316c450a84e881bf129c4e880df06610fae253858b07d51c762c5871c8deb274406f88068c53162c31446bf894e1afa2b7c4a70de9157e253856e805f037c01743f181be27441f843ff81be27441ff43b1894e274406f855f076117fe06f85fe8bf7037c4e885fa8b9f037c4e885ce80ab037c02a410981be04222c0c9d10b011b864e886e0801727440058cd919dd0d8625389d101be157c1b0450d8b1614322b3c58b0acd28ae2538df6944b274466b4a2393a23352510c4a71bf11ec604b80890f61287e1cf834702a21682101c2f10406074a4ddc9bb073d1ffe44187fe943b21c44cf4049809219ca4ddc7d113752516174894494372484352890e942f00dc0074a138132043a506c1610cf5282601b80da82e305c433d47ff92421a943ff4a038d4a205a12cc58b0ae60962500c57f19e127fe53681650d4e03b413149fd9a26337430d49fb93be1da44e6489994ea229c368461794ea1acc06880c50c2e1b24537855514e6229c489835514d622643e1888d0b560f241e189fa8637274406f85ff0b021fc418d49f5810627d24fbc9310ea9185e30b80cb019a1d4c161833d0b661a7453746578cae0f3a30bca73019603343a982c30c2e12cc34e8a6e8c2f27dc1cf83c30c2e27ea4f9ca6d007e27ca4fdc2c3057629d40bb89f992ba192a4fbc0cb019a1d4c1618a750a7e29b44fb869d14dd27de2d9800114e61504299876912ba27dc4c3850a93ef25742ee898d0aad27d62428939082d27ce5368161039b14fc0e649f193be274a063c0c70e6127be0a980f3055127b642087af0e8523a6040806511d10cbe240832e93cf14fc1ca497394ea229c4b9459b9396220c2cd48fd91fa370a2c5c58b1dfe2904780458b8b1629c236fc9d119ae1b7a4f1cd0107650a9e15382a3055106860d08a6e93a3332c1188ccc906b29c46798cff1069272619e84f189e22b0c27649c58b4218b24e1c08d0c5922164478ea890ff21fc442829e937f010c1cb49bd8d7a1032454c2a9007622a2021c63f008629b24ddc0430d1926a605e80f30e61268e20e8aab083d268666e857f19ca23924ccc16b05ee099238bc5f90f4d1c566188c2f0e2e1c5454048e38906016447148b1853e22c430048e38aa60dcc1da415782c6055a1f4c0df14d6306440f80548503168414043d181be0fa447140df97da2fbc1e880df14d50f366738cfb07990c161828504932f20e46e747938a6a1e4a4c8c2930146105214ec447053a20021f4c3e90212207c60d4967869212041df48f785f6202c4d0466b8eda19aa174c45d05d11dce21588f70ee50f5e6eb83d71bb124ee1e78d111a4923fe0318039021d23c607682a891d702cc13b47df8fca241224dc2e30935169e47586608adb0c3427fc223108510e63ef8a7287a729cc33c85a68663157c2b6843909fe0cc41e98e48879f157c1e7440d8abe103230cc55f0c311ba62af86e886bf157c1af48ed908621e22d3ca731432169a475cb210cbd232e50487e2917f1a6447848ab8b62197a3b9c7730551226636488830a0a229c53940b993d6275205bc0b9016e074a449c30b059d036e06d80530ce5217e53584fd814a23b2138c17f09f909a613882690c5901de20f80770829217617182428fe737443f944ad94ea229c256478b94d601643c5482794ea22cc33047f58d2e208440b47d98c3e38523cbcd15076618843cb411794d6016408b47c38d92118448787bf914e29ca3d3c811155e1e123cdccb50f4e32da1e6c57f1a21041e6eb8dd9020e0f323aac81b104e2a023a5c00505551d1e03c89348e1f1c3c1fa4741850e098a389c26304be0bec047868c8e1b02644934547888e151a36dc28b050a29fa331c88b0cc51abe1df8a9d07751a563df87c1053d19f62aa80590769119e23484668cd31ed43f344d591061352331c6ad1359196607480e7073914662ad851913a5195653a857b0cc1194e39882870bc5174653489b5161a1d1a2e2c0a508f610522b8ca7512a626c22afcd3305f634c210dc21b194632aa253cdef1bda22ac53944638692107c0a783bc84771c3438982aa845f08bc11d829e83ab00b40ea444592ba21e2221c05908fe0ed2103c207040629fa1e5c66f0ca50eb603c892900de02fa19dc9d5163e272a19bca6b08f60d6a019c03300c607d218fcc8f0c1e29b465f8cc1041232841fa42d38ae20b4a12bc305117d094651e86628487088c3aa424190821a5c3a0423f8d2e205a036c4631112)))) (q (q (ReplayFast.packedGroup 6 0x24845358a75146a257426a823d0bea197c2d88a19153e14fc2ef8735050e0a242d082e3093605ac223818f05fe139c446844f028a0ef21a1c44705520d0c1de444594de29b45388a75088a1fb4534444585c6066c490818d088a063a3bcc7110ef116062c086108d7b0fc42bf86bc92d3284432f48fb92421a644d9439d94da00fc17582ff058e244c08289ff0d922234223839c90130dbc231432d865a288a0d1ca6d05d6068c4f947ab94ea2024427431f8f560c7a466cc31025630ba324cc31185e1924099425783ba095a341c0d9142d01d610280748bef1a0c5354515919a103211dceb11d66044428b85150bed0016002823a8b1f163c53548ed8302267214cc03d13cd043618c810c852b341c6848299052a111a473c9551d51233621a86bc913f36bc6e186230c2908a6114868c8ec726dc3b1484d818a2132195ca6f19460824195489b9b961c9a42ac30d0935214e0f0857f1a210736536803f03990a8e1518670901325a427c87dd069907ae536853f03d51fae69486188f8332fc51147b386d22642024c0490aaa29ba3bdca7512a61dea3b9c09d05051c9e6f08a2a8dbf29d450c87c10cb51a0e18c83888cef0234223404980921fb4537464985be08ea31aca75146e13e42ee43d587aa1b6a195c3f50b010c1e183832a883301cc041841884af1a7c12b462b818a213213ccad504f11786538822502f218ba2e9ca5d1d6516f606b889e8b3706040fe458b8b02339a2a1c09d125514461ab89948877088c2ef44358b02186a13dc0bd04f50fa67148e2b0f3e0fa21f5c9f914e90796536819b05c629d44ae88ed03ca05ac17843e991f61dca1e7c61b13790eae6e583979c3a0db66f0831f9456382217ac7eb14550bc653682e303361a9a094c735050a0a2c094854314fd096e1a483c30779096615380051199078667381e083df29b4171885483d7214c53641e199e2239c67d89fc838334941e741bf8552111c1b64185811219da0acc0a30d42050c04482a8809329bc53a895d1dd6012471f8a6912423a8453681bf0a8a194450d89710c9614fc242888b111229c4285865b0d9e1cec2d88e8f02d6139c1118a6d02d62a7c538888d1b8606146798c0307a20c7c5118cdd19ca33ec64787ef0436289467588350dbe1b8c5348a6d1d8207a4171862f07d205620c2c73505c6098c3128184837f29b429f8a69124229d453682e312ba19ec0cd818f110629a453a80b1153e29b40cd873505c616f44ae867b111a0634538830b030a1cc40f0816b0d4d06f64b28711111e3aa475c861304b1063e46085050d3612e4535418d94ea257451b89a50bb9061614485a1088e0d241de415982d633743118daf1c2a01ec3128447073600f40de8dff055232d421585150b023acc1f5409794ba139a048ca750d2a12b2035c0a50c89012617a81eb031e114421f844908aa29a43528a6d14ea25744b8864b0a7e29c41cf8397068e0614021803700d629bc02482310b86196c3678a570e7616c4096841f00ee05ac0a781590e42074c10184e705f20242024c18514e229a44908a6d07460eac1e185a1012e0bec1788abd05f21a344a2808f0b76012412f409794e216f40f782a91556107403e80830c55024e04480970ced02460c68a7e80d7010c53a895d0c9629c42ad853f12e229a43528921034206fc0e089cb1116222428583a3078a0f0c32d86cf0e7601dc2d085b110c2107c20a84e704c6096c535818d00d6023c4da80910b7e024c38084350ee610ca17ac1eb14ea257433d8a6d05c61164537819b14ce0b62137ca7714e907ae3418a6d14d229bc54f8a7512ba192c53886a508f2156c1b8826f06e229b45348a6f0ab2152453a895d0c9629c44b886a51242156c0d0819d03d607a456581991396274c1b4888b11121504285865b0d9e1cec17185b102d61c9c2738043087629142e1825b04f20d3c04780a50f6616fc2c58a6a84df14fc31a82f5046208942e1873b06d200041a7898500ee029c13783cb0c920c8c2cd42f586e22a7c53a895d0c9629c453486a508f229b42ad87350a2222642e08a3b0f9a1f3c4bc89cb13aa1dbc404832313b2277417a85d306ae0ef41e185a112560274052872114d6073c2be85e08d0729d44ae867b14da0b8c537819b14ce210a2f0c0430911144639a85590a9229c4536816b0406178417c89450b5a16ec145851109cd1786536816b040615642a48a7103a61a0c0f281e105161cc2288c92b0a1e14442f0443b82d611e4131807b0c4a287c223843b073600f44f7889b0b4129de2be87e31416197a533c1e502d61a9a3d9c47902d61a0c2dd85ad083e06342734683928a0ba43d94463869e1a0a0f7ca7114ce07bc18c874914d60aa40c5846294cf29c42f18a4308c602940c58a6a928b0dc44a2463586e218d401b8441072d29963d58a2a94c70e7c54c839c8bf717ec2064a6187f6103c388888f0ef31de43144a5f825a170a17aca7505ea226252ec5150a2e0aa23ebc0dd0fad0bf617982fc8c8f382c70e8dff02410dfe02980c306fd16262c486468d7f2864334400f806a003a2c7c0a50b1d16164e38585121d185630a86be94b7034406282ff120a29aa52cc461072d295e53a89af0cb50546534833502020544239497194ea28644b84a55891a1412529c55314dd294607480e7072d293e289899e949b) (q (ReplayFast.packedGroup 6 0x1642511ca23018629c2527c9b5075929160b481ff09cd21d60b5887494831acc3588a6b00b217dc53a8a7112ba192a237c89f0d8107fe07880bd03fd011e023846e82830ee40a083b48cef0cd414e85970c5a05a433b49ed8d6227b251fc8410f8e08fa515c50b0cb5288653482f701f1130e1e184c293ff157c37b49f98cde2452343c3c30b4114c6298860d878e0cd214ec3c307920a720f2c3c703c916160cf872103fd0a764fe829c89870d241df41378d0e29c207ac37301ea258c085813714d60164252864b14e225042fb444f94d601644b184a501ae192c2fb8a7085b729d43dd84ac826f04dc53880f512c629d416d88a70d6225c411184c3098e0cfc1b38651074a29a4172860c86cf29c418582230eae154c4dd844f0bc60aa41e383c50b8e16ec4ad807a85b704dc53880f5021629d42a984a50986131c1b38a69114e282419f81b3061617e411186b505b61d5c16e82e70316113c4dd85e30b8e16ec400444f8aa626ec46a85a10552015c12f80890c850e3623c8059014a0c6406b811886cf04dc0618a70865f171c197413781ea258c32540f594ea154c5108a2b114e03d451586b114ea229c5108553026e29a4412897b0ca227e44dd85a106ce015c0ab833d0ed20a4c2e182af01460e343e68122871b205c420895d0e7624aa1b3c55314ea28ac453813714d219444dd8a2112f627e449086b1118202c446a83b506ce0e341ab830b089e1f343e78122889f154c3b488250d6206cc4ff8817058a2104227858481eb29ac4358059090629a42fb8651076a03d40ab8940941329d43dd8a191339113e3ab86bd0bc504de51586b114ea28842a9844f04621eec3e687cf141226ec09b805702ae0cfc19e82930b42022c172862c826f154c53a844f0f9a28ac35887cf141226ec3e387bb0462288409b88d5078e0f1418582fd8b421d5c15485e3011a171c2dd82fd0c59113e5158a75114e28844ce85b114320cfc172844f04462882227c6b10aa626d41d689bb0c1a0e921d6c5a1075a0aa2095ca6b089e04aa138c5c904e128ae2a98ae71439055e112815684e30d541384a258526170c0ab4a2394ea257432543fd94ea28541fe4a2194ea29c44ae864a847f209411f4a1f848229a245fc31914e121fe43f88be943b06cc2fc852e841f083c1544a1b80a20ee250bc48508fe15121cbc92f072e38ca0decdb70fe6374440386ed1c4215bc37e81bc91a729d445088d29427276c4eb4a09927a21fc0824a018552111c02883c093ff06cc29741af836e06ba2c2c30f0aa616144e0899503020d724fec2a505420aa2141c1730505237e19087f10f8121ae53580590632163a245c687091621ac51f88de829325e448c4137826e05241dd43ad811a0eb2306c6c90c1a26d445449f9826e05242d548e599ca23940e043258a6e0c92190c60f0642200a43bc49110ed26d614389b48b1f29ac241858e93e726ec2f149ef92620cca4ddc051079223520d7c1af052526d60b4859688b711e422d49b3829a16824d8c6db0b2d267632e8b410cb52646688861892ff258c4e5485d907221724b4c07b055104ae09582a8925324a4154494f9bca15ba1ecc9bd0c420f620c1ca5303050fc61ec83f10c4226f24a2c8a714e90e061c08462913728dc4a746cd9b86188c44d46658f8e199204ac09505250eae6db83aa87e70fcc71443fd8d9a213a1f0c3fd07c123de4108a028f5b38cc207439d86160e722fec22f081d073e3d685fc804b00940e748d990a2373a451ce35081d102651a8a1c87df0fbc204417d82fa29fa433c10907e921766e7880f9bca201a3fac19b101d03e601f846101f104ee618813b185d04ce71186c3026509ee3d787f484431b0c110415394e2054c2d0827b0551054e0a98349082d214e66e8ce50c22214a426ce231c6d191606b864487b333741ff89bd1402173a0f2c6db07b2079214ec29d05362002120c82504811ba60e481ed11b1095e0e182568d3b127c115869c88031ba4200435f86be1002375c6e90dd514361af86ea87fb14341fe43ef8a1a0fba2b7ca210add20ae5108e0e900f288470643af875e289210dc21b1449186669586189007330451146bd9482173453846538ca629c2342c96914e91a0e45186848c8f219c53445d3914e062a2e0c9b114e914660f6897e8187088c401400f8186003a27fc23111ed0f362a08518815702cc05543a980b60ea2117c64714e507861e681e0843b0874117440d834e1a0a17cc6bd0819080e49786c31c6504ce71b8e3314c1030604580c0800b30c461780050265063e4038eb28307060c4ae8a74830729b40248a75146a063c2e0853f12e205ac32f85b109ce060c53787ed14d220ac53885dd0f9a1f3c118855b0ab225e450d89cb06e2291410182f904c506161be84fe812b02540c2419d833621720ccc19d03320a4a2e7c5cf081913fe0ce8a08888b1114534420394da05ac29f81a10646080c4378a4f128913562e98eb0837b193471b81bc889f29ac0928a128727220c4e5427f84ee01cc13f439187220e4a222c9bb07350f56688865683cb0f542d0418f831e29b4537819b03ca0c2c1cec2e309fd07965388a6f03ca063e5368a6f03360124222830b031e0bac53a8a3512ba08f4426865f11ae0b6453585b1143224e44cc839c831f29bc222830b14da066c0248a69094e) (ReplayFast.packedGroup 6 0x1c043fd85b102223a8460186d5103e00bc10d800b12c6220c3118dc31b5e2224445888d1d8207844ef8e8f1dd6198411889a50d2a142c5388cf319ba34742bf8ce90dca33fc2868d150de61fac41c8dcf1bca15bc11e8cf314e23bac4ef8e8f13c2276c2a086ff0e02044440f89630c7e1e0c3c7895107b60e6465b8c8d0682131c25b8a731bfe1a241e483c7078a1f0437a826f0b42268417e800904c6070444f82f512b6382c45b8133031238a211ec68d0f021e3465b8c8d0f821bd44d082fd0382227c17a8ca31c1620ac1b08e231c721bf41fd87110c523ae4754888f14e637fc26441e19d8229a448a86ff0e02044475086d50436002c40f8c0312c6188c6e18daf13a6155c18b83131a3a124c5378ca311be29c4679831b061633ac41a823d03c20b5c37186eb0fd6070417d86f3107236dc34687f30d9a1df431f87750ade20ac6468cb705f2227c7058e230dfa1d3c7758661052a1a5466e83611c72130474783fb0e2218a475c8ea9111e103c719879f0eae111a264c121081d130626484c112a11fee4b1865e8aa30f243a743b394e2037453580d114d2038c18b855114de029c18589850d6a08dc475426781921b5410d800b01a229a448184c505fe245406e8a6b103e306460180e101c629d44b188830c46370c6d7890908b2112c446855b138226e476087531d4227a44f287fb14de328c46f8e8f063633ac67386e31a020ecc37586f304ce28dc538830b0b9a19ec2a1426794d2245438086ff0222220c6d788891116198432f89a50d2a142c4298d1d0c320bf40e08839113e0bd46db8e0b0fe615bc1338a1114e5099e77587e304de099c7008a948ff71c0c38289e913ca232c54b85650ff5232e50788ca95370ed41ae812d01661ad2515c34f0bd523c609684ca8fa7111c2654675945629d22edc1fb007223c2262c4c50d6a0acc0688a6914e619bc4bc44cb877a2a7c1df44c594e6220c2298a9d08961164484845314de0344534866f0cf21f4c4b1867b025a042c7508dc30192237c06e8a6b103e30646018ca30636339c36a821b19d634041d9800b0dc6214c30c840119ba19d4000808f0882223417f888b062e36bc31188390de6373c6f2856f1536258c5348679011e131426584c10b82234c12f839f068e29c44d182870bb52a6e74784a31dd618d47608a7119e615fc30d86571b6e1b3454d8a7106160f241e185a10c5a0bec15b86471a3a044417e889f1c162a843cf8dff02652a863ab82a895372a6c1cf4a9d867a0e0254dc3cd077d1f4e24e888d067a1f4a54cc99d14e92a5e41b8666952b38ac0994a9385f6209416a44219d6a3bac21047678c861d9a548c287032d2a3e3908a6e83ab1c8415481d509292a364ae8a86807307ec01c835c95171ac4520c93d0209273e52089ce8cfb155402c83b70cf927ee4a989fa85030a045384a89942a27ca38ec8a714e5199653a8a370cc91ae6775895511a61ae438e433986a20ce22eaca6b014a1752543c9eb11060cea340c4850b562a7c1de43f1844606b40b1872885330f2414c41cf87e2073c4de44938f961a0223bc6c9073d047e53a87b5146e124a089ca6b023e11dc08944b185520cfc2584a859c6a24ba541c17303f603b43984a7d94e202944954283850e0a0a016c05d005a043a222c33508891636033858c94f7229c4bd4a7987860d2453c893d0b5529e60828a7290b321643b6876f09a11aee248829f09a21aea53bc8a70ca116160b98584887329cc453843894c305cc13b4a578ab60d641da83b795de0eda520cb3f139928fe259846280e30204038841a860b25e41824a25852612cc4afc84512bd237e36a8a6f194632ac46f4a2399ca20d4680879693e30c4c4f84a1786aa11e433e80a10f2127ce53a88a70cb5275e4ef89cc8f1729ac23f80dd0f15173e67985ce831f063c758410d94d6027c086496d811621d210bc643144904ce40386f90265083e65a8cb714de085c107487f85f620944b6486994e205cc317482794ea1f1c434480d8f8e19822c7ca75116617622a7ca75146a209a298c2311045113e35a823711250f3e2f385f114fd0d9e172822310190bf666e8a7119e615fc1e7418b934e001207ac37314ea03d44538a0881eb03d453580590316258c25184a50c9629c44a085f6831729d407a8a6b00b2062c453855305fa055c1b38a691242194450b83b50bee0d3c4a0436785fa03d4535831100b2163a17eca7514e2257432540f58ed2062c3588a75114e154c07a8a69147e230432880b114e20c2c11188890a86257444581e58a161cea07ac0f50a6614c419a81e507920f141e18a7104460c2c17e41e594ea2574325418b8316154c0f2853314390796251844e83171da423c8a7503161f3c3e6823113e6258c3258a71144603d45208a69104a2bfc2a9830b0eae0d9c2e68a311452153c2a181e509121c0c38289d686cf295c53a818b0f9e1f345118a6910fe27cc294852512c6295c32f85b10c9629c41858479031608c425284a30aa6130c2a185bb0b8e1ad41b3824305ce0b7412a88010472298446a4a678b5a12ea530c0570c85295e4538a74831727cc4b18a2314ea177423c864b14e21734534830b0aa6088c2a188a7031527ce2a985331439275e3bf85b513d6275a2a1c757098627ca0f2ca710c7e25441cd845f088e07942a14a539262))) (q (ReplayFast.packedGroup 6 0x33cc66e8daf1d823bac0628c1904ca097422380e501ce1d3c6178dff111a1bd419d80d30c36260446286571d6638ac0de40eb81d630120e2c1cd0f6e05ac4cc81c50a9a279c19f8a8e839b29b40b581cc8d0f060439940258d660094446868714d6031406e8a7314d2230453a4687804a22343598a7506e20dcc1b7895d05f21a1c3b4869114de1c8c0128a75111a0dc435988c114e51c8e53485b314e60fc408288a714e224c43e387e70dd2282c3aa468794ea009444686b306e21a1c0d18a69118229ca343ca75004a2234359837106de16cc53488c114e500960128a728cb314cc3f4452f86b20ee2063c173018d137629985530a5d0f7635e8a35074503c61cf87d107b902f607880bd03f50f761cd8043066a1a2a192c53310f214ba135c55b0a8509a6058854282bb00f446e40f794ea25741cc402594ea03dc53482c905860aec35982b71242229c1928a6d02d61964535802501620f7407180e10882114c34387c710161eec538826f08c61374149808f141a0574316826904d6050c2f1468794ea229c19282c905860aec15b8a6d02d61a1a1eec6b301ee29d44538a69064a29b40b582c905860aec15b88c107ba1a1e536853f109229d41f58a9912ba29c4198873b067e02da32cc0f714d229d419286b301ba23041ee8a6f01aa0adc53a889907d61dd453883f10ebd0c963598a7501ee29a449088a7064a29ac06e88c107ba29dc2a282c3057629bc1f5895d14e21cec2f089270eae25042238493869e1a021eec7cf0f9a25e2192ca6f01ee1acc1668a75064a114c534824107ba29c2012ca69124224e4253802512310f761f884630d690c96534882514ea229c49088c10a8a24fc4988769111622242858a6f102e0c9441e83dd12ba2a644ac8a11141615943bf863082e327942b240f781ee229c53a40f7941229d407b80d10a7e29b43b485390a7a2b9c29980c514d605c42a082cd05860aec15b895d07d61c8c1e6898714e229bc444832f1376142c39d85a50a86178c23a83c30db6196431640f7892629d445382b70586033406583eb141229c407b82c90586058c3948a6e81ef0a4c07b8a51066a18b41e4868689270b2416180cd01961e0c0b18293067a124a3c1c3eb14e2118c2d9872914dd0e8e5388447013a09f4148808310020cbc24083a3082d05c64418a8a82bb05740b8431d91160c723c0c55b13d623523bec43f0d921412231c33d08c51dd62d88a73114e2a62260c0cd006a13020fdca6f03f62a7c0fe47238ed2273a380c9051b8636bc4cb42bd8f420af410746e98f8e2442048c8891116024231bc3130ed229bc18582d8830f219431b874e82fb061c0be42ef85de0c0a368c34d14e919ae1bd8a1c8c8306043354487890e1902366c19d14e1059e100816703ad0a0653880a505011026618812b185d0d2e1a582a887db27ac204432581ea0c94536413794d60c3c185813707d91a364ae827993d6272a13bc27904ed1a2611886608d0728d41cc8b210cc119be172850105b118fe17f881505b102de2f180b70ca518a611189b48bd70d9c568862a8baf17243d945cd81ea29b2269c3490996053c4d1841d14e2029c42084d287bb22bc1ee44bb851612ea287c73b09a229d225dc50f09750c6e1aa831a8abb15fc3ca8a708aa30dcc4df43af875e32d410d87ef191e32345698cb688d729cc491846a808b29b431f8044874f010c1d341d583aa29b220fca75083e268c35e880d14e10566113815882571c1c09544c5913a23ea260c01112bd12de41089d08927005c51f445983da21da218c82110fd103e4f58a5684e31554138432586e60c9207cc0f914d109ee420827a87a7281453a433986de0ce21e5c8bd0925055e25281568183089c06043b391761ba21ccc97714e90e0600e8019041d0d86011801f041d0c6e2e4841685fb29c42e1828085f324fc4f4855c80d701ac53542d78a821caa0f2c4d103c9081e2e385bb040d09361df804b076908f653580a5066d00a653a8a370c090096539813314ea29b448484591116222401286d10ef608c42858a7105c61fd453740259112222c5398a6908a60b5c229802902660934444888b14ea29a45368459004a08c428589a514e20b8c3fa8a6e805308f401442d78cde0a7c159823d0d690a5656a825c8053222c444829f05661ad2012c88d088204cc536826f02d614fc5398a7508a6240c48482ff079628ac05380290b6226bc2778341067e1a24012868314e2168421d4029933a29d2012ca7508a6242422580250862106c35e85d6804b2234220813314da09bc29f8a751212112c4ae818d0cc21af453881530552170c0788029004909be01e8550849b29d45348903121229cc1e98a19049a222c34a899c84cf1c8c536426394ea13e427d40b5816a23aa0f0c80d14e904ce0f08909098a002406e8a6b08a604cc35a82b314ea124c4bc423d867a0e020f0ca710012078419e86b507e229ba0f0c45314de0fc41c086b4831305a41314133869e17aa004c0e301c21d4c13380d101ba29ac48184c505fe306407080e3019229d4441888912121164220888d0012034406e8a6b14d20bfc48a87030e0a0384071896308b2112c2208a37146228d45148a710efe1734321855713a60c4c1d98a6f04620c2c2d282d70a860bec54f868d04b618fc2a885e28013190c53489150dfe) (q (ReplayFast.packedGroup 6 0x8401181fa81f703ec1ed8186855f28f4534429993d6292a0cac1950db6299a137ca6b08f613f2133c3730cb1096667f8d148107233412c407380e6020c20d42658f360af211fc479098507ee23c807683cb0c8c06441d590261f3c3e680c8838b29cc36488a7122506fe453893682db120c207414f93be13ca097c55b0aa6155a096c68314e9042e3868a70820f20943b48a0281e305e43a840eb888e155450d834a80df01bc03c86b6816f008c00f8a6d02ca1c8417840ad85e20814536402b8b6201ea014c9dd105224945078666804f156c2f44009801229d2012c2870955002600480250196038406a8a6914d6129c5394025804a009c06e8a6b01a229a400489630a9e1f343e784c514e5009e00488b3004e002445986b3127221cc00488b30bb1009e53580b70bb1002600486b3004e032c0708a750f9a29a4157812314e5009e012802701c6190c0048a750f8e1eec3e787cd015a204c4b182c905860aec15b845708a6112c01489790b3229bc2ad8a9b00a229c42a184c315560aa42d0862d128e01f40158292819316d4346406794da05ac424402b825a268a013c00914ea1f3c3e680250d66009c25184a50b6629a40918a72804f002453a87cf0f9a25e405b8a6b01921f1c53887bb1dd602b4409802512c60b3416482c305761acc15b80290b32156c075848501e20ab4015802709a212541ae83b914f2243c2c680670b42182c31640f199ba1b846798a710afe1b9436a821b19d233fc68a897912c6237c4d08619080216642ad80291b863b0471f8e150d661d4c75080f1016600e439888950512135408386f3021627ec6d78e8f1072373c6f2856f0dee19343bc888f12ca38dc7108dff100d042e5398123039a29a2078c485052604bc098812d049a16ac4d1814f0552168403e862c81d71f3c3e68979020a29ca05bc7cf0f9a204c012896301b2190c0148979090603aa056c2bb0586002453a87c70eae29ba030c1690e8100a64f5839280130b2415b80090ed229b453780290a7e1caa014c02900c2037453580d114d229cc2e98a7480c300a400487690ede1db401282c3057611e40568a6f14da038401282c905760adc102866d03f6018405986b5025e23c2056c47914de29d44b18a7307d6177441686bd0bc60d2422b8453083e053c265407786e21f4a004c02901c600940708a7501ba29ac0688a690c86258c16482c305760adc22b844100ee29d422584530882115c4b186b3056602b405980b701660acc072844b08a6115c4b18241001229c4398833b14de07ec2ad80ed13760d7426182a900b61064354850e816f29b405b890904de209c330865b0d4e14fc39886bd0b6203b420c8303112102de5368a7501ca258c2cc89cf14de156c2a0872b04ce0d7402d864f09a2209c33087310d7a262c20c84d303a901de35a810b025a01dc05b8023003e258c120800914e20cec537817301e102de0b68a6d121209bc53188270cc214fc1e186bd016d05b64e782d714dd01de4b18a6914ea1104229844b02da039422b807714c60a6453a814f14e60aa416d816b0eea01ea03bca6d048229c453784cb088e01dc53988a70e7505b653a871d083d03c62ad85db0e6100a60148a6b004a258c15d80f114e202940b6876d0ede143c05a8941026204b4430416d805229ac0788a71014a036401280d514ea190c4b182bb01ca120c075888b02da29c40528963026204b420a86bd0bba29ca0b6c88912820acc0f280b481d7035416482bb0b32156c1ac80ea81e300944b1864b14e503ae1ae80b3128204bc09683b481cb220c3464029805229d202fc5b10f5500a6012896305920b0c15d86b3056e1dd40728a6907ba22344418889111605b401483c900be258c28d853f0a8229b42ab855b137629ba02fc8490ed2209411f8a6f00a226ec2ba855b0a42155c4ef89e113b6017c1a08a730872229c490825d12f6023c075405f87920064078839b09ce1bfc2be805f0ec60e8a014c6b305760b0c16480250eea29a40b68963059a0adc014851b096a12f429f853d0a72150453685570482156c5378a710eae0cbc0e28a7100420d2426181bf08ea0d1a0e2c2a90b42178c03d87310d0e143a014c6b305760b0c16480250eea29a40b68963056e09940e98029104212dc03d854d060611dc154834914de1a042a288a714e500a64b18a6f038a1ba43b6802887bb039453486b3118229ca1d1c8ed03f50d1e1fb83f90db609f2181c341067e10e44b4426594d2090453781c594d207144908a72838b29c40e288a714e5071639d8913149212141a483c3099505b64b1816d097e131c0b58a6d04821da4412823f14e229bc0e2834707921f44078839b0dba017c2a281fb0c8213420e2c1c5114e29ca0e2c73b14920d241e1839f0d021f442a2412f825e00ac14941bd8ab60cea075c6dd122903960128775019238fc4b182cd05860aec35982b714e6229c54482db13e6192c2ee8e8f14e218a407280e90f8611a412e862d111a12fc263828b07ba0cd2072c6d50436002c66e8ce90dc636bc01280cb12c629cc3258cf319fe29c42bf8d150dd618a435e86171d42385416682c905860aec15b81c5191a0c844d086191072039425f80ad098e0c0c2598677066a06441d140e584ba03ac15b82c3059200944b180cd0196190c3258a710c52071464681cd0afe) (ReplayFast.packedGroup 6 0x172c1f2867a82f705ec5398a7508da226a0bdc5cb07be0f8c0bd884501ba0c442aa835514ea01642418231097211b416787c90f9617e422683b505c616d453689eb0675172e4ae8a7482f729cc53a83e502f60c444ae8a750b960fac53880a504ed05ee1f1817b0f220d5402c855509060f041ef817b01ae0da40bf8a7102ea29d4188896103621f14223803514da287c1b143d187a2200c65182c88c2f037418882ce8c231fb4537460f80761d3a301c9bd041e10d2220ca37088117de2c0893b038215fc2bc45e994de016418881f28bb71fbc28d8195191a306460182f707ed173e5358c19103e17fa2dec7c10fe204222d5c2370c6d169e21a87f10a5d155e1a784ca89c3066c1ce423f86e208fa184c33509c2139412e42918aae20d204cc3090522026413e436b80b20daa2bcccf1086913be53f86db0af113ae2778ae709d516665388cf30afe33ec4c841098212200c6518866815314842c580a9191909ee370827a805f146c017458d9bce201a2becde7105515be6f3856e8af73794415457590a2374216bc83905ad070668981c0875f0ebc674400b875e002a10dc21b19d1155e10d8cea8a9b086c00545458dea1842297c6f50c35148637a8ce687a30f44307419587a21b52084c1090c1d025606b8094832306440ca44dd86e61372243c8a70d7d00960128a7088c70dbc23141c588c2071218ac315090d12ee2d684ba826f0c4409b44c1846218fa1bac3750981143e35e8a7c89e7143c53a445983921162271c5a714e9115e1f1845688d322bc23443ff93c2249454b40f1844a03c21fac9630d110cb64a68664865736bc0fd42cb86e20d9213dc6e307ea0d7a0fdc4e3191e1fbc10d832b09c6323c3f7821b0a421bac27981fb09c6148428686eb0596347453a8c8f0fde086c5368a6f065a33ac1ff827b04461b5a279ccdd19d20cb4511432b8a5e1bac41a8c8f0fde086c1968cea85970b2c68e427b991e1fbc10d8a6d065a13cc195810904f6216460d42cb94da0bac16581cc8a43138c64787ef04360cb429044e389c6328c1d744fd94e233cc2bf86e489c7002c2a281fb09c614bc375834719d629d446f810907a2306c27e8c048a8b33a4371850d0dd63474511834714ea15141208c1b0212237a2a2cc0507a2237a28dc1090da913f62e98a7284f704241e88c1b04f63012279cceb09e5138e2718a7489e7339c4f144e399ba29cc50c88a70cd10d1e5388cf30afe0962190c1ad048507ee1a384e30fde086c279834709c61fbc10d800b09fa0d1c0fd8a6d13da0d1c00484e30fde086c60d810906421484375851b19e212f453744fd99ba33a437186eb14460c8408483d11836301453a8241065913ce5388cf30a5e15fc3758d1519fe33a466e84fc87ff29c4678862104b107ee1a384e30fde086c1ff8109183621041e88c0503f61ebc17288f70e8606840e643ff8642148467586eb13c60cac67343d3867e0cd21a3c4e30fde086c00583ff1a3a143429083d30a5e1b8c1908ce90212337460c82e504460314279834707ee29ba1a3c54d14de076c0d6810918320d9c1a38451088603041a78292868f07ec0848c1900b206b41e88c05183615144458a6d068e29d22a2c5450526153c0828a728a9f0d3c36c454d821230641e88c05111a0dc41b781fb14de21142a2c0c111f2243c4908a7289c7138c537452f99e629c4005857f0dc914860058ceb0dc5059e29f81668a1f257441344e389c61b5410d850f14e233c41e986eb11be146e6758cff0f2d143e2878c8f09c61b5410d800b11be33ac37186eb144620d466e89ed10d5143e27186d50436002c68e850d0dc6237c67544e389c6042460c83d1180a306c6478a7519460ebc00584f3048229c4679857f0dca1bac68a8cff19d2337427eca7512ba0b6c53944f39a3a143406283d3061a1822271cc8d033629ba269c7cd02450ffe1ba800d098229ba1e9ccf114e2002c37286e30c42337467441cb8b620f4a016c02d11fe072a038ca6b013601c4087404b80960aa207cc2eb01f103ee01d80fa87b30ffc1ec43ed8a0629741f643d987b2173a263ca6b00b2043225fc9db0c6103ce079859682431b0c09044bd94d601642fb414b8692052c20b414d829a13a225bc02100320b942d0808d044618b225ac82f0d1d11660f884e308b102a61048a6e812b0da404a404b8096019405444ab8af629d2247c33d09d100de1498037144911de534808b144111a63e587dc88af005400985bc88a729d416d8b4112e5112e2488a74888313e43304439811e022c247428d8ffa0a34538441f9b86188c379441d879a14ba05cc8830171013e08e804f02310d9623c836488370d3c20e40858a0202121fbc19b0971076e0ed8ca307ed10662fc89aa87f3257433d43f7996a0aea1c1c34f07060ed21faca230fd50f762fc89450ca10abe53486a5055d0f6e35e8660874711e42a14393911a0dc4460434b927a212a1a3ca370f6a25743a68602818f031c538434194e202744fa827c865f29c404e807304f904c61a7813113450c8e5378a8314e10c0e1b989ba85e320744148a80854721bc45842018a7e1da453641658402059415142d78dda1bbc47e8dce859b01642a983b485930f441fa42c38236026c08c42bd913a23ba15dccab0f810ade53489210d3e27e20fdc10907a2306c34c8c04830f))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc4ae812c8cd71eb41fd860e8b9b159c2e6465188820f82272c4e50ca119a64a5873f144e277c373886312fa0cec45289830c01122e49c889d09150b0e18882c2809f120c052804e84a3211c49f825081ff03fc49a872c8ccf031425c46458c8a0f42332cec10c2509e644182788cb306cc0da89ce8caf20fc4238a808cab1ab4365465189be0cd2327c91f1066250a16dc9bd19e214ba102c88d067507f665180de834329cc53a895d05b5013618c8205009a27ac0d081fc8c33159c30c45cd8b9a0f82322c7f10575190670e862306d900be08487f1005d18fe704861a8c631c6c2df85071d4118a649986131d2a1ef22dece950b79186e2c68e1d0c9a15cc38889650ace221430cc3e11d72173230bc64d12ca183e38888850ace3ae41f785cd8c26110206fc3b11c6a037a202ce330809172e4aa87188b8f255475545bf911e1c622dec88f1d55168e7118e388b1b388437d45739c4238e22a6c54d0dc915b62a686e28acf3bac36945459dd615ca220ceeb0acd094e4868253121d0a8e151829e80e701cc5384193888229d20c8c19303210046008856c82cf066c0b343b7927a0eda133c49904cd06be0d78a7084ef09dc5384099813229c2290c5210a890dd600683748a430f44290402f805e1f022c5c94b13b227944ea45898abe1be2161c48300b20b0a1b5c0a106d513f6299866a8017002c27e451599e21452018c8bf006114a63d0879b0a5115f61aa85d684e338542be409d8a0609c2039c09d00e624aa2c2c48508f204122bec6c704fa38822bace150df638846ff829484fb15ec13e857c88a7114c53a456d94d6029423d864486ef0ddc2b644538f7629cc229456d807e14fc19e8a58830f0d240c345378446168a0b3c2eb007e059a146cd09051a341a29acdaf05290cb61968a748a531d2c107422f845e24ba1dbc485076e1b62002c36100090a5e5368c8d0f420a5a1e9ccab0b790ae667983d314e1087e1b883c90571085610a821e874f204c4e5421f843e0e9a28fc58505511366393857c88db1da450942959b6e0a52032c9eb00c90f4e2c583d2824b162c2c0410f94d6026c092810e852b15d414a444d890a11ec46d43a98c4621721d3c3a90b120e9a21ec35711c510ee1aa84830cf910c60048d1c88471af42d285e28343258c0d085291395080629985410402273206dc50301b5105e4538a06880729c467887b50f31012e1b1804a87cb29c4679857f0a290f6e2bf88e487a733ec1e0c57f12750486090892e836f06dc53743ad9b72370c17a8dcb1c1215f471186fd07f638dc71c838d8c3e385470e4389911a1b2421e890e822f29ac188811686b729c422381af100104860908a72844f089c350425193d2094207cc0f914d10b6616c8ad105a90c562e3831485a729b40cf85370e6908be70a822e859f0bec4e242c58552111c15cc4610c1d0a5e4338434852b203c2c6827d91fa372a0d4c30b019618220bdc3750525019e0d48ad1057214cc0bd806714e603d4537418394d602941ad417b86e606a45398945141229d4162829514d20f74058818314e6251414a8a6914ea05ec50483730a6609f43e787cd0245060e54c8775059e29d40c1843b0a3e0a5a167ca6d01ea29ba14bc4c30b410a560d48a7305722b440e680f514dd09f640a86a50eea09f4534418382d614d40c1833085030f0c1e9427d896e0b941118629075a111c1e941a9801229cc537819d0b9905ee0bd8a6d035200242fc819d14dd06a62fc817b14da06a413e82e305a509f62fc817b14da0e1407180e10ece29ba0d7c09d0b760a5c13e41838b6228542ef89b30f2505ee299818302f629ba0ccc3c3067e0e6a0c1c22303060c2c53741838946129435a85f9030614a4167418394e603d4537417b870a154c50e4153878a11d41df414b89860aa2077c92308c2141206dc49909e10326427865b046211b2018ca71014a11b456a8818801f0c440188231001e0f7c1f1884508a2185a057c549079d01962da833a801f003c5368a7307d60f8c1ef80af030a0192057c00f14da29cc0bd8311006208c453a83eb07ca1d5c53887cd0f9e0f8c1ef805909060dc40c282930bc205e42018731051201dc22381e510da0f0428c818280cb085c538400f80ca29cc1888031046229d41f5875714e21f343e783df00b2120c3b480f506e203240078a7306220fac3ab8a710bc205e42018731051201da007c36901ae0e3406d83890906010c007825b14d204ac34b84d9091101965398311006208c453a83eb0eae29c43e687cf07c60f7c02c8483035e0664536876901920dc405787570ed203240778403076a0ef40f4806504b60a02077c62f0eb207a431c40af871a02bc2f0873108060a2403b403187c60f7c42280dd14ea25741f284830b9603bc1ed844d0caa196c2ec8a370b6229c405285e104ee0da40b9803102960374077844d14ea257432a8a3707ca0f6c53985e106d2036c53880a500b2120c08c8389001e29a434b87070086122426c840d14d9052e2b683f90be20b74493827d11a2178c0a9824b0692052c2738417084625d2077ca7512ba29cc1f283e300b2120c3eb83eb12e2195432d8a710d7a16c405283890bc204643c8836901b6186434b8707124203bc02185610b7e1224536808f05f610c40b582948c33003c53445cb94e60f94367417b82f6) (q (ReplayFast.packedGroup 6 0x6e5378a6b062201640878363039e2574247801b05620afc189836b108a0cf41a784cb076a111c1e68626803729bc535831100b2043c1b181cf04763b042b58c031d1e3a8464686231b86065466e821b1836042468e827b0de6288c3f58ce514da006c4ae858f134a06f40f9401b9c2a12f412d842119e2083c00d89a719f6135449d88d905c236bc5328db70aea09c41fd87110ace0f8422086131d7222142fe8ca30105018e2ad85e9092a018c1a482a884770dcc2968328839f29b45378a6b0622043c2b187db12ba29ac256836b067621141a7840e821f29bc4ae848f14d629b402c8a690d36037406a80d9021e0b1c15a82c100de073c1b985690c860ee422341cf839e22344608a72839f29ac1888059095d043e53580d901aa29bc4ae8a6d0922043c422834f081e12b419d410f94d21a6c53580dd021e22344608a72821f188c6e18c03032a337410d8c1b191a042468e827b0de6288c3f58a6914da25747478a6f1d421a6c53580dd01aa03642488daf132e253c7608e3f062228dc02c84a11c2a12bc00c879f120e1b1408786f70a4224ec6db8a65121619b4138823b039e18f470e868b1c1213fc2ee8e00895f2574256833b0ab607ca256c18d14e5128653580dd0d36163c4d288c114e512460d9864309b9123e2d887bf109d10864ae8a37088e0aa41ce80630b350ee60b4862509d50dae535831101aa0daa1cec7810a22132a0f9c1f3088e0ee2174c2e90e9d041670a8ea11d1e04121ccc47906a615f21c5c8a1073104161388e0912ca041430d418f94d20444323882f106e063a1c2c96b069a1a8c0914341843615b2133c53306e60cfc1e1839e80f301e4154424d85f620940e941d79d1e213436189651266221474a871b0f7a1732082ce1d110a3ac4759871b0a2e26dc2b3859d020a0f820dbc4290975020e60d808314d504f60ee87c909f5038635184208107020c0eb40938ba6024a06dc341038e0e72049c53304ce0e142a5835508f206dc09e83bf049a08b4070845b0716024c06d442b914e271c12b88050699108634f849083af188c30a41b99d4237fc5398e8f04760fa470a8e0904e2075a0dbc1b7027a06e43218462882f282c52343ef85ce20021cec4d709890d0651c84d7098a1f2415c432b9806173c53442eb845a14043a9848e80d301a420a429199ba1e7c21582910c050b86311894e839f3a3c75081cf14e50ae62348a4c8107337460182c9086a020c53441ef94da14fc0f74291851a269c2ce427f9c2a382470e8ea11d1e17f436088850e36159c1f084410c263ae43de8eb11d663a5428b89b70b3a101213ac6bd0bb908f604a82a883df08ac116835303de0a4a0ebce1d0cd506ee2fc81bb01c6158a0b0ce9502c1073e3268965110a1c6c30b85671d623acc1f78517136e11042ce8628837f29ac18680dd0479068634d8ab7037e2cb44604083839e07e404141679d7209d20b0c5c70b961862082c6290881020e66e89bd01060f62005ca7512ba068453a8a73114e2864148830b00160bac0cd8091095a088c32f884f0ff2130435e80c50196034c0828a6b0d9200fc0b3816104fe0d040bc82b882c314fc22389e70e9e0cfc259872102c2075a15cc34f0b65068614881a10016066c1ce429194e229d44ae80c714e509d62df842080e716b41e7400b94ea068468e8a6d00e6258c5398dff05220b8443580c7114e0244111832b09c609d46e186bd146228a419d855b1946002c6d7850d0c461bcc2af82b906160e8a15cce3f0a0a248448d891f180a24b415c432b85c201cc5368a750342088c13a8a8c85c329d45398a1900e6258c08f8a70852337fc539807312c629b453a81a11a3a2234293829105c2370c435833b13d20dc471f88a709c6141451489211236247c1958623180a24b4379855f05710b86039852714da2a3453a429194ea29cc50c807312c6047c53842758a4a1e9a063ca190f6a28dc20b404180820c72039c275191a1fbc5368a75034234740398e3f12ba29cc45384ad090e0244271823114e21af45188a290616235c6ff886b0a0a36bc490891b123e0cac3118c05125a0f4414887eb05ae157c15c85530bca17bc295851d050213b453a88a7090e29c4435895d095a08c40d0830b11ae02443be84e3095e296c3ef84a10ff21cbc28c82e1073e031c1ad44ed9376292215cca75090e32343f783d105221fac6d7895d114e138c36f8091025a38545368ec10cd22a3419d8e8f1b8626344c0899719463a84759880f0592186c15c831e818f031c4d484ec894324f432a895d10da264c25087de8c7f254c4eb45f38bf20cea039ca7512ba01ca043c0d10a020a4c1b4808680e70684068827514da29d423c837114e617cc538830b114e12b40488223025a138c36f84af0a621c5c35e806508a20cec0c380730ab60c8c16245f394ea1ed4256427594ea25745398a75114e28641958daf034206cc76081b5191a1fbc5368d1d0122213c27185f30676275c53882751d1e18fc53a81b301220cec45384e30d7a28644278a71095a08c40d88acf035a0da41b889eb030e118c23c812d108a01cc0518a61058918fe71f8a8d025a28a44c0898d1b8638546ff8ca31d663a84311886b0de614142af891b124224b460282bb05920a4415c87eb14ca0a5431f466d9b6e15d4138861689431a54250412d94ea) (ReplayFast.packedGroup 6 0x33940ca821b14461664538857f06e204340378ec100ba34743b484bf0d2e2094323843104460c2c3ab818708f238541a08401083e33ec3118ea11b863a3c45389210e8a04cc17c84171b5e04443f189970ac2253c02189611bfe203c2c6800f06e238a4715879f112a0d1421784471376001c0a0400f8f120fec388856707c211043098eb9110a1eb470e8e0914ca0f542978c1900b223440528119001e0f2409389ba801f29c4052800f04460c2c3ab84790b420aa44a38081012a04c4231405d8c46300c0ca8cdd043632341e88a230682339401285990802107c6e18cf319f629c42bf893b11b2253c5378a690036207c0838a7314da04340378ec104460c2c3ab818708f238547508e8f0d3224842e88daf14ca36dc138857507f637fc704827f1c3a227c4de852f1832016406e88d1014a04643838915011e051402c847906e238a43cf889511d218e402e8126828b1eb4442871b0ace0f8422086131d72044400182cf0c8d049e09381418ab21524174413394220ffa086ca7514d2006c53988a10bb204343e787cd098904363118c03032a337410d8c8d07a2288c1a08ce5004a1664200841f1b8633cc67d8a710afe347449d88d9129e29bc0838a69003629b4539806f1d82187c40f8ea11d1e1a6449085d11b5e29942bd86f91bfe382442683fb021a17c40a08a6d020e29cc534801b0d3224e415e8133124229bc0c3847914ea22842ec802514e20c2c1118a3512ba0dc402c88d1014a046438382b7122a13140478235073a0f241e383c512b627120a0cc190a5e26f444f86c30f5a221435c871b080a159c1f084410c263ae4088879b19460ec2086ce8f0c46300c0ca8cdd043632341e88a230682339401285990802107c6e18cf319f629c42bf8d1d127623644a78a730c3e29a4537801b14ea29b40838a650af61be44ae8a351142088c18587571bfe382442683fb0d3224e415e81331242174423c85d900de3b041b8881f1d422a4c0e888930c8e0b9c16e81ad0222183c3d686c3113e26f42978c1900b2029408c8707056e245424484c5011e010c11a8239144a0e741a7835b0ab2110a037c2230aa613f42fc80f5094601ba083c01b14da29d45378a6914e629ec49f8699126224842e8818f1182121425388a71c7e300c0ca8cdd043632341e88a2319ca00942cc8cf319f629c42bf881f1d1e222c4448701021a24ec1ea8d1d0a5e142c60c86f1020d0436311819519ba086c1e88a23068233942cc8401083e253c6d78a7512ba29c41858223111a15fc6798ea114ca36dc2ba82710c9a259438888851d72059c2a28ea507c23a54220822f0c26227c760855300ce27044dd84c31a3a168421189bd0e6214bc0c08c19087a2652012ca7314ea0094534801b14da257451b869904a2229c490818d1232105c34285d1126204342f989e515021f8c32b882f0c8e1a2c31d86350f720aac2c38576821b29b400d8a6914ea09444ae8a73114e105c51b86850d3224840c68919126224b41208d1d19ba300c64683d119ca04342fb8ca3059104363118dc31806065466e821b191a0f44534801b14ea29b453780250482347413d86f314461fac6d78997129e28dc4ae8a730bba01b40868a651b6e15d4747810d04e20fec00d8a6d14de00945348a7504a21a6453989210ba2063445389191262063c4ae8a370d0a105c2ee82311c2a09041b88c8d103e3a84601860f0bfa227c0a081871a3a0dc466e855309fa10644dd84a318320a9c03782da82830cec2ad89e513762a044178647037101b6760806d0aa613f2087c9a512b1043653a8a690036036c539410599ba32341e88ce514da148402a8104804b29d4534801b0d32020c539402386e214fc0b58a6f14d2008c01083c3067e06640128a6309ce010c238847d0fa2142436d8712820b24ec3628cdd0bee24ec2ae852880df055c35a8784809700240ce402785c60fda00dc01b14e900961548857088e0aa40a284ca80370094537801b14e2002425e402594de29ac00d8a71004a02943c5402594d6120c5378025035a006c5388a6b00b2009c53780250336012a013c36f00dd00965358483003629c44ae8a6f14d60c6402c8a69004a05ac29f885505c61a6c0ae80d9111a23045394025804a25745378a6b003629c418c805914da012c446836f0676009c0bc806e81b329c41118a73114e096c04fc5a1084622ac2ef406f821a12ca025c01b14e2088c5378a6b06321d5c6e18c03032a337410d801b068e34743f58a710afe33cc60d8c8d0212339467d893b11b200946d78db714ca09f41a08401083e0b8471f8ec114de29ac18c80591d423a3c5348a731bfe382412d84090a5e26f444f83ad03ae187c082402594de06cc00d895d14de29ac24185330aa60dcc538822314d60c6402c856902820f242118a73114e197c2d8804b02d207fc522802509d60e3c04f8525119e1242025c22314d60c6402c8447009601bc06a80d9056a1242086c9410219006e00d83eb14e5006e5378a6b003625740b5853f03360b8c0ae840d062201640878a6b14d21a6c06e808314e5043e1fb848f090608b4115850106c612cc19e8343017a139a041c18d1181006e00d83eb14e5018e1b884cb00ee0a740c4401b94d6120c537895d14d60c445368059021e15ac1b181cf0476006c446836f0676103c031836b1089))) (q (ReplayFast.packedGroup 6 0x7940e488ad039627ac4b185dd07ea142c000886d0a320254026406394e2290c52f85c4809b025c4cf404b93d629c418c896302d622844388a3507420fd43ae81cb030209d4398804b0f9a0a242da81e5009a14641f684e680bf258c325405380a629bc5358a71063229a400780370022011402e8a73030a258c23d80a50ffe27ac02f89630ed229a441281850946129432180d706d2089c04782af0f1e0a6202fc33b110e220428582750bc20da40a181bf0a6d014e01b804500a629ca02ec037001e29a453b8a7280af0d4c05b80ad0d3a07bc11e404594d629a40078037002229cc53b805708f629bc0c2853f02d6017453880f106d2011402f8a6f001e29ac01b801102d629cc5348a7712ba01740c28a7101e2029418c853f0d7a09d41188757008e13a445381ca80bf00b45388a6b014a0c6413b81730286292415485c300e20cf40f381df09d2091c0e9402d94d6029418c847b05c600b2022ca6f14d2003c01b804514e5017601b8a7307d5015e01b8a69001e1ffc539404794d611ec19e833f01ae02541f3401194d229bc0078a6b006e29b4539804700a629c4111896314ee0c440048057014a0044535805314e2002453b847b00d609bc4f5822312c6209445386431242105c22b86a5110604cc21c846d0e4a1652008c1d504ea02d4085801080af1ffc534405392c6192a023ca69001e00dc5398a6f14da011653b8a8d036617e41bd8324806f29ac5378311006e0b8c0cd804509c2210c5388231113629ca022ca6914de003c535803705c6066c1888a731242229c1d2869b0d461a7c260849b09f629c201bca6b14de00dc20c800f151a29b201bca6914e6003c4418257070a229c4028037034229b45378a6b06222a341fc8533036614942f785e50a460b6416e804500620324131848f10da1464278833109ea04e412a824b007202fc3034045806e003c5368a8d0a4629bc5358a6914e606840d989eb1106095c1c288a7089a2014188804500a601ac5388a3704c621b43ad835c808b29bc0078a7314d2220c12b88a7100a0e144f58a6d151a0fe40d980370a4a011415984250d760a7c0c080ab00ad01160d08a6b06220b6416e852b0bca17bc299844d008e29ac000833d032613c453888d10306011442f404785260dac537404582fa0e7c1cd815508d6011c0224057848a265201bca7314da29bc535800f14d200dc20c8a8c806f220c54680371181012e3e788b90cc100de34d87da804729ac04d88e1022900465358319014a0044141870a801f29d4011853f02d629cc537800f0aaa29a434e82e30336057401b804b06e2017402b806314de003c0118a6914e605ac29f82e30336057401b804b00ba015c02f406387320d541a9847906d229c40a984cb0d6a0a4c1e387b101d602dc0cb824105420a6c1e782d080bf05ac0cd853f05c605740c380d880af0d4c280404b8aaa229c4908a7b0a0a0d54058888d11160edc26180570096088c175805f14e1012e02586990105012e538830b02ed00de21d8a6a804701bc1b88c03032a337410d8c8d07a2288c536862314e629bc00785551b863a3c1a08a690d3a00dc70a835506a6061c21d804b08f2008c1b489bb02a6175c1538c19103e132c280829314e233c4290807d078e0904297899111b23474200841f129e26f417a8db904fa09c42c683fb00d217c42f3829d0f6201dc281817502d219c4031820b00e501a6534869d009609041a980230a020dc435a85551376141c74781d11bfe1a6404982fb1c12227c76086471c3a1b042fe83e90101018e23c83550d3a008c1b483530a020a4c3d8807702d20dc4265829d00c601b412f85b900d102062028160806f29a4539800f14de01bc01b849d0112020404f83c90786036204fca6914e6003c537806f11420dc42aa809e81b31554165805b0d3224e406d813702ed027e1aa80b1077d02260078a6f0d3a012c03740818462088c2808a71055a28e415c407d991a300c534881f0a4229b449d83d51a3a14bc1208cf2806f01bc537800f0aaa29a4539869d06e2012c4dd803701b629c2037ca7314de003c2aa8a69114e24841aa843b016229ac34c8a7b0a0a0edc4468051098601bc0bf822306161724041865280df29a40078a6f14e610ec535869914d2020c538406d85ba0fba025ca6b142e1e2a01bc01b013900961a8836f0775008e2aa8057070e0d9200dc5c904460c2c0bf82890ee5003e012800f0a7e05ac53782e30336057402e802308f2061c01b8a75001e0094537895d02d60b8c29f819b02ba008c0c38a731bfe0a9c70a862314d2006c40f8dc31d1e300c0ca8cdd0682086c51b83eb0bba3474270823100da33c4421825906221fac60c8401083e00bc201893b11b2253c29a858d1b5e29946db827107f609fc44f89bd0b4e328c2ff403794e21384111830b0b42271400487570e62178c15481791556022403e8369083600da011ca6f001e05ac171853f033605740128a7512ba006c5348a3514e617741c582310b62177c0118a7514e629a406d801a804729c4270804b0b421a5c2f3802280bb066c1b8805701c61f12012ca6f14ea29a400d8699001e14fc0b582e3033605745398a7b1182229c242888d12ba19ec0418a710616036454f84c3013d003e53a8a6914de006c536810714e625746018cdd103e32340128cf307a2) (q (ReplayFast.packedGroup 6 0x11400b80a50622000c0d9848300b2154c1c183730986286433c88310ec219fc12789150452010c11982ab119e0b7c095811901aa085a02bc00f04460132024c099100100e653a8a37007229d451b87b512e500e62fa800e805337fc5398dc31b5e1e8c1b68e1d0f5a01d44514017800629bc024800f08a600e4535837314ea29a45398a190cf200a449088a7090e1a645388a99002e187434a404d800600b42a98373137629d453488a70bea02c42618422809329cc2b88003005a29bc2a98a7306e629d45348a710616088c4538048802f000c0ab81b3002d00e653a895d14e600e40268a730ae200e2026c00f1432047a01cca6f14d6013401c800e809b29bc5398a71000600b42a9837314ea29a41858223114e012651d8268807329d40018a6d12ba29a434c8a73007a17e401c403d94ea29cc22980a8807329a404840378522188c1cb402d806e29bc229800f005a29ca01bca75000629a45398a6f006e29cc53a85d314d100de5358419114e00e434f86a3008a29c41fe8037001d00e649088a7074900b6004800314ea29a450a83dd01ea229c536832d0d99005e2fc8017005a113a018ca71044628ba016c02d000500a653489210071009e3ce859f1d1d000e024800f000615c453940198a6a1e8c037836d1c3a168c3d68070800f04941e085790381000e5398a6f0092003c5348a750bea226435e8231000e143c31780030d4a1f343e7839312f227ec536803d0e5e0792003cdaf180606540248cdd04360d1c1a086eb14e215fc6798a75017e1dc44c882d714de29cc00788990462234c2fa86bd0022385450a88a70136252c0318a69124237fc5358c190192207c34c85d300be0e4c6e183d50c4602c414a87a300de0db470e85a3004e00a402687cd0f9e02dc0c3814912f229b4647820f1262162c2b282f10fc6328c003883d0d1617ec10a889f0c661b0405388a31256104c063828b0b42101406f89bb084e02bc00c40279bfe29a453a8a7314d6174c3118daf1b86012466e8cf3017e1dc4538857f1806032440f8c1900be0f543d1836d032a086c1a38991052a003c4698e151c3a168c1a086eb05ae01bc45380b10d320e4c5378899046217d435e80111a3a0c2c01189bd0a8603ac44f8a9f1d421b0412d88a3041e104c02b80b31c7e138464681fc800729bc118862f030221a402485e1006229c418c8011114e29a4490800f1296000c4a58a870e5e09e4536821d09c20e92001c0450162025c02c844704b60ef43c08a4906ae0d3c001899b12821cdc01384bd0ba229b201ec04914de1d6453883190eae111c2418059001e252c46a825b0f0215242ac81e90bc6053c094803c818f29bc53880c700ad0326651832a818f3a842aa8a9106aa280205fcc031946020a05bc37114de29c4024800f1296277c185812f074502d66e18e151b5e29c42bf8cf312760eac059ce1512662a1403ac29108dd01260248452807b0f2401e8074815b33cc538857f0a9902ae3c480aa80731a8c01c40ab8c9a2594050409f80ae16f475086310a0e027a048ca7501222302038c9330826015e473871b00e60f84220807711ea01f2024ca73009229c42438a7480930124537807114d229cc49080a514ea2574453809100ae1e2c4874057808a29a2024c04914d229cc49086790d322454382870300ad01c6539804914d229ac33c89210d322454382870300af015c53a895d1432229c048833b02e2197a024c04914e901b603687d900e101265378a6d14d229cc4ae848714e202a40248091008a2302024ca6f14e6121c538830b12ba088c5348921114e1c2450c8a6d033610fc224845508a2197c09686bd00920cbc191844714c502a62438a7104460b8c3fa40a1910a16fc04fc07300ee194204dca7512ba28c432f409794d222341b888c0812b1a642348122812707e4106848a811f0f8c11687b0811329d40e3813c810706543228a6e810329bc28d83d280fb3aec33240779d721992039cec10acd01c62b7858c80df157c2c6406d8ade1be2035c267115101a61c58a7480c7105c53a405f8b4e29ba02ec1ab0321015e4f0864e80a700bc65185ff015229bc2c087f10a4100e60298a68804b29bc2aa83c900a200e4012884480a718ec3b0404d8d4a1f3c269402f805e29ba025c30b0a85011e53a8661167a1972022c69b0d3212f201bc0e1018d0066218819c80230064008400f801e29d2008ca7100421d245628a48801f003c53480110ba629ca016c4a30649008e538830b04461d5a00bc30b037500465378a6b002e00c400b804514de00445358a69001e00dc5398a77030a1d4c24e849f01ae126457e896302d61f1c2ee86bd147228b451980a108f60da40a1841509ee015c5358a6914e629dc23d83690bda04540ad814300461da41888583066e1c2c4f089db0f0e065c0b2859305360a8409f8147086e10cc479877f107612d200bc05314de0044535805d030a011429f816b006e003c5348a7300be29c400b8a6b14e2029418c847b030a14fc0b5819f06f6128c25282d30c8614942e1836901ae089c352871f0eae023c3ff845d08be011c0ac8207072209342224017809600b44f58a71014a0c6423d896300c629c4052831912c60acc00b82250166178439882fd0d7a09d4144833f0f9e0794456886d03960132031c36900c61af413a87cd0f9e) (ReplayFast.packedGroup 6 0x231c71589ff101e18043268789131e260c07240338a16010415480ff01fa00cc0bc808d01160aa425989ba8097003c005806707d629c425b895d0ed21ac417c806301b612fc05586bd0096222c44486750b6228444da850b14de038c0648817107a033c540404b94e2257406d89cb0b0a29bc2ad804a8157257400582e50156072c33087cd12f20e9c1008a6f0ab60a044dd8a4e80830d2419f83b7072a016c02040e592ca3a8475980a081c7061c162406780ce0fac53840e18a0214cc00582930c86058c2758071029a0aa206fc6231b8636bc538857f12761e8c1b68cdd07ca02d444f861f0405037642d892881b329ac0628473090615aa06bc82314dd033e14789ee8193206c3b486b105f212fc4fb833281870cf419a407d80fa030c538407d8bf2034453a8a73114e257403e40bf823a21f205cc6c3099102ce3d180be815f255c53a409d836606d40cd863f14d901762a983028043008453740478016036c32f85b110e900ae06d802b0cbd00e6536816b05c607ac05983770a0100d66ff8094806329d4118822301b2011a010ca7306c2086465b8cb5042600c4010820f041229b401a87a50f52026c00182e514ea257454688a707f2018c1a48447007222340c68281099629c429e848108ea13bc53f84cd0b7610a402e4039867627a40b68a5514d5008604d8031000612dc538820914da00841328035196a32dc3d487a514ea06344ae88a7146e0cec04487b900c61a144f480390fca033c199408787f229d203dc753013900e6535811b007100d603d81ed038629d453988a7006a00c4001809b12ba03940c98a71096e061c107407b94ea29cc453803100060344172807b069a036c0438451116a02bc538830b06421ce40d88368810f00c4001803514ea01ec1a68461013629cc06d80d105ca32dc65a8213043203941b8818708f2116c10785f10bce0234216862d00fe0a9424b407b806a00c4445807b130e272c0438031000600d453a820914da11842a0809b14e6036c45380d105ca32dc65a821304321e941c080e513d2018c1b881870efe116c10782ed011a0f3c064862c810f00c453a807b14e6036c15688a7000603441728451116a02bc538832106d101ee4ae8a74806b29d44ae8a750062000c172820914da03440398a71146e1d943b584d1196e1ddc3b48cb503ee181433085b1000208c406b809b0062000c172803502c601ec10780b9030d00d60188003041229b401a8087041e2a1c0c340db94ea08c411185dd01b328dc53840d783b2078c42140d58ed20c4c063404d946e0132067ccb7196a24fc52940c785ca199a026c4f90cb900c60188a73114e29d2018c00f006206cc17280cf00620134063895d14e9033e53888110012090a063c20914da32dc65a80c7018a0bfc5358a75109e28dc33089a5121a243c129893f04e616445058a72818f00c403eca75146e19840578530809b29d44ae867b09e622d2018c0310bf229d4441800f00fa296c17285ef0bca06cc65a8cb7041229b43d4821304321e9453980c71106003c52d82e504460c2c04884f30fc229ac02688d114fd031e5388a3709e6031c1fc8a74818f0b6425c830f14d624f41a586550a0a1a4c1a6848d141607da008ca750cbe196c118801080fb29d44538a72806300c4574800f0062033c53a8a73196e32d403e8031090a0b9428e852b0bde17941098219070211d453f80c907f2082453680f514ea026c1b08cb50c5a02340638547038a078c05440c786c232d404685a90a8e039c06340cf890629aa064c28113f9031e0f182d880fb29d44538a72806329d401888a714e500c6295807d059a29ac65a8523076a077c0f183bf0bde17942fc8cb7042608641b08153053a20042238031060229d451b820914da026c4ae867b04a2213c33085b1134a1414139860b125a098448e8a6880231af451b801080fb01f42fc8a75069e0d24107895d0cf6003c53a809b05ca023425b862d14e201fc51b884f007219842d889a500f614140b1890b0b66040203eca75114e29ca002c09b19ba3064040877100fa07041048004806b03441be8035036219ca05fc62306d902de23282ee8167002c1728a6d034607344b681a706ee0a4a038c07102d213aa057ca75146e0782055ca75117a1f3c33040a985fe1ac416c40a794ea29cc4538a1512a6197c51b8a71094a0fc4537409b8016003a04ccdaf0c4607ec37940978a0221ec1494095901e017a039c2230c6d009e473871b00e6009c1f0409184461fda03ecc1914d63374003893b0bfe01de146818a807f00fc64640758a9a15b43108cdd043500b6068802c80e3033c079401d803a03f4081809514d5017e4ff80aa80873854021400b801629ba027c939009d015e29c860c809f1a6415e4027888201dc013807c809b0294089404981460c9a022c0c5061a013a021cdff052a1e8c01ecdff0c8215ca01cca6b018a045a016c0c505fe29045354017909a0e342d14005983232344338297183229ac21a800500bd003e539803914de005c1888a7314e2010c5388a6f002e0c44001802d090601642a9838314e6103411b800f14ea00b45378a73114e005c1888a710006120c02c85530706103411b83731376130c28f81af12ba0c5429d84e3007a1af42f28048801f0134007404394da015c5398a75114e29a44908a6f005a)))) (q (q (ReplayFast.packedGroup 6 0x8c4057403594e215c453940298236007e0188a6b013629c40e1810711920132006c00d14e629c4094400d801e01f4006894914e2020c055809b109e16c40328038801b29bc0078371016e11e40238a71099e08c404d82e5023222d41ba85f11292197c2d8800d003e023408b8557012d003600786231b86026403e8a731b5e29c42678d1d001633740188c190a36086c678821f030e0a9c12c87eb132e011c01a8ca301021dc449d87a300da026c118877b1d1e1364006803d07f622d408c89490cbe16c475085f106e202dc2308e1509aa013c05081690b2e00a414e8867007e1d3a023c00f14e2020c055807d14e6026c08c808b011e2524537865f008e16c4536808700ca013e007837101c50036007800b00fe37fc046800d14e2133c68e8cdd19e200c460c8a6b00fa29cc075804f180a00bc3f5851b00ea0d7c6d782d70ae23a3c30f823101a2008404980d7129201a45378ca308aa16c43f68005021614d40a1831f030e038c10f8035002e19240b484d51d420fec2ff8597014204c444f80b880ff003c03e8a7314e203ac0188a6b009e08c406882e5001603e4316810114da01fc08580d7129201a453784550b62216c071400d801e29cc53880eb006229ac027823101a2002c172800d01160f8c04284770c5a102c2088a6d001e01f405b80d10216035c53785f108aa04b205dca7309b201b41b6864d002e03da03ec00f00fa29ba043c00f00160b941168086806329cc00780310136002c538800902d202fc4a48113109e16c42cb80ed017629bc0078949018a0b9418880c705b206d44e5855b06b207d205fc18d14e1021e045885a806b003c09e83df067100c600780ff018a036406d809b006200d45398a6f023a1df42828921017e0aa43f6894906760d240b64035801e03fc537809b0fda030423f8371010e252416280d5006903660078a6f14e6047406c8483022904760c68a70822b003c0188a6f0fda252419d8349081d03fe007814514dd03de4b280a081b7003c06280d6816f02dc00740d7801e002404d811301ad02de2d7853d016d0306537800f0062042c3f64031801e29cc062809b05ca29c408c80c10a66002453781b3062203dc063866f01b60fd41188379067a197401880ff049204540a8411b813629c408c80cf015d045e007800b05ca04fa07bc009083103d600782e50016137c26d825c8183003c1bf8a6e814b25bc04d8a7107fa07b40264031813629c408c803107ea13c204dc06714e500260048a6e80f3216c03c4095801e0bcc108813502350026539800f00121fb2001c095001e026c66e83191b86030400180f50239000e0018d1d06ce18ac651811f0042088c06281530bb60aec6d7809914461fac4cb80611c2a10ec24180a5008a05147508dff029603dc747805e812b003c11182e514e6019c4a483190136011419f812b149e16c432f405f89aa025402f83f3050503de0cd8a6d036a088c4a48a73022e05042e089f1111a09aa030c00f000618ac0cd8a6d1292026c11182e5095603dc2d880ad00c2111c2418407081e081426540f5801e17ac07a8a72823b1fb400740c1801e030409b811d14e504de00780c106ce18ac53981b5108a120c02c8809069e0634207813680b3003c02c8483004604743158145035a2114259804506850476007848300b2000c1bf855301ea0e0c08e829282a7114471f414f92ba29d20a6c8c114e9052e6e180768167248c03540779b5e0ea2021ccdd000e010a00bc01714e500be28d821b1446096403b802e806f385405987a3044200dc31186148167337400380b282931214097814a828f29cc0f881c90609051606282c2800729cc0048a6f0fda000a04ac89507ae02520a1c2950b1101b626c806c807b385401e414194e61af42fa413f888e0a744e140c38966030c0bd406f80de1f642c4413d8d3a05ea09cc7ed001d04de292897e826729c467983da8263337415385a10a2904be1e48a1a824f222408781dd0386049a096c29d0995014653780510e7a07d208eca6d05ee057c0d2411b850a0c1a015c11b001600aa042c0cb002a0212014c11d005102d608e80b481bf047406f40978016025a095c119084504a644d8a74824f0464302407180e2003a05fc0bf14d1043e08c810e8093012453840b78bce02da056c00b096d01d603a80ac824b14cc32189c9042d048e13d841e823f328c04d8cdd075d002e005800e823b002c0074009801229d208dc8a714e9027604e8a74809b013453a410f821e29d208cca3714e9045e31f8a74822b10ac53a411387f229d2088c45914e904363468a7482172a3453a4107879629d2081c6bb14e903fe1988a7481fb198c53a40f38f8629d2078c9ad14e903ae4d28a7481cb0ecc53a40cf89f229d2064ca0b14e902ae3e48a7481071f2c53a4067914e29d2025c95314e9002600783eb14e20024535830d018a175201ac28107861072004c0670ed20024441868c8013229c0044033801629c425b802301c50026033895d0ed2188c0078dc3013236bc35882f900c600241f58a710afe33cc25f800b19ba0b9425b804b111a0dc41c48aef139627ec1008e3f019214144d688c1121a29bc651855b1d1e123470a8c050616008c1d7883d01060d1c40b87711322265c01980ab131a26044c48ea11d6618044618e2b006902ae32f88c51bfe) (q (ReplayFast.packedGroup 5 0x3a43a740159d1e00a400a80cb011606a42d585db0c5a076c1e6828702660a043d182c51c7e02ea014c001001e02b42ac8549000a370c04c8daf005200cc71f40298002188c6e180090016337468e80bb00b200a43d140058002003c7588eb309aa144c01d83c9012a0012014cc19010204ca00fc00d0aa629ba006c88314e600340c6802314dd0036000800f001a37fc5398009015a3a3c6e1888d001615fc66e80211a3a00a40078001015a111c00f40299b5e02642238029137629ba014c89505520d244b382810052130c11f86af0a7a14e429f80b11c7e306409d8c8d180a146c084852100aa041410d8a23132214d418f8143002e19344b2809f031a037a014c0010b7606da00fc001003e0c2c537401f801e000444680090bd629ac0568a730166088c17280a905b2034406680cb112e0d3c10b8a6e801b29cc2b8800d004629ba006c88d001a004e000800f04460b9400580ad01ea111c184400d801e00040468a730ae228ec4468a6f0002003c0058223061626ec0118543001a111c2408475067e0a0427280570a7a136c4d8400d8002088c1858a48800b119c3a740019292003c000800d006229ac5398039013624146e18099001629bc01a87ed1b5e3a3c0048d1d1c7e306466e802114e20464678884f024e1a14064890d0a0a0534078833b127e37fc4628c051c2a38ac01789ff0fd6193403b878913ca25946518715013e02042ff8005006d000601c800d006229ac04d890514e6003c1b98a6f0aa6026c01c800d00562434242812f01e614cc140801306ea002c1728a71029a00f4015800f067a00042998a6f0fda0dcc2a98039001a00c4535809b121a1414079854f003e154402d8317063a00a201ec5b302f6140404584a900f216c44a4884e8057026c53889c7024d004e0078a6f06ea06cc0188a6b01360b945388119002608ac321816314e610940a7818d01de05bc015806a807300340188a6b0d5a1aac04d8a7104c600e448081468073003c537800d00120bfc1728039006229ac356809b14e21aac01e8263001629cc0528d1d19ba33c460c8699180a00bc3f5851b00ea10046d782d70896213c2d88747000202247508e3f0a0a37fc46288c71c56040c0888dc31c2a188c01f800f14de0dd4539805d0166021c070403f8032328c002403d806229ac35686ab013629c401e85b10da2213a01ec00f001a00c4535809b14de002417f82e500720744355803d0a0a1b2453986990d5a029409c8a71023202bc36880cf109e231c072803f001e002c1728747093214cc295807101f612c201fc98f067500f604d810f14e100e60188a6b0d5a1aac04d8a710232) (ReplayFast.packedGroup 4 0xc2c0098a7300ce0014005822305ca208c3048139036a06b432c80ad067615044c7898d0cbe16c44da8149088e12cc04584c7014624e458d85050efa0c6c0a688c700a2037402080490c02064a001c00f0002004408f8ca3129229cc033806300120c2c6e180131c7e37fc002800b19ba088c0108d1d001a236c48b85db003e1824602891f01320aec7478139036a066c0018a23067612fc6468a6b18321fac4f4886702961c54003806f07b20c7c326889f002e048405c809e803f003c000830b013a1822009c00114de0c2c00780010012002c0688609036a088c17282d508aa00445398067000a273c4a485410502087c00940158002003c17280730c21004e527812b0b62197a008c00f0002004400480ad14e60b94537830b012206cc0d48157019a004c05e8124802300445398571004629ba008ca6f001e00040258a7312de0024053806705ca02440088013801e019c00280cb005a00342d984470966124a006c00f000a0bfc068890c800b00140338a72800b0004007888d0012002c66e822305ca3474006855b14e637fc00f88831b8636bc04c8623015a0014006855514dd00167508949031a29bc651811f068e0dd42ac85490fda1fac4cb8005002a0004007800914de1fb41858949015a088c0a089f10b4a1824009844701ce))) (q (q (ReplayFast.packedGroup 3 0x184535850501fa231c1514017801e00040048223000a007c172800b0c5a09b40568e8f10460c2c0098e3f002229cc0338dff1c2a21ac3be805f003a29d2006ccf302661dc418f87a3002e02ec4b284d5004e037c022870e800f000400780031d42004408f8ca3129229cc03380631b86004c71f8dff000a0024005857f19ba008468e82ff018a034c006814d14d6306448f8daf0132301449c893f0102188c70a8a230fd6052c03787ed0676279438a80530bfe24ec021801912ca38ac2098027118a213c05a40038002003c185817f0faa000c0658025003601ec00040038002003c00184850aaa05fc00889490012) (ReplayFast.packedGroup 2 0x3a3c0cd8a23024602b464687eb1b5e052c4cb862300de1934006800f0002370c004830b0016001c3048011000a19646d78d1d19ba047c0108ca30446176c15d8a230fd6265c6ff814b0a8202b409181ad00063a844a4801314e6019c17281190112213c33085b1010626d422380c3011618b413685b7002e)) (q (ReplayFast.packedGroup 1 0x14539802d002a0432000ca6f001e00046e180131c7e00446ff8a73000a00240058cdd0446008468e830b1946047c0018ea1000e176c00f86090576) (ReplayFast.packedGroup 0 0x780010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080010000000400000000000000400200090a0000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080010000000400000000000000400200090a0000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080010000000400000000000000400200090a0000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 79, 84, 87, 101, 114, 174, 204, 219, 231, 235, 250] 0x4000880080010000000400000000000000400200090a0000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
