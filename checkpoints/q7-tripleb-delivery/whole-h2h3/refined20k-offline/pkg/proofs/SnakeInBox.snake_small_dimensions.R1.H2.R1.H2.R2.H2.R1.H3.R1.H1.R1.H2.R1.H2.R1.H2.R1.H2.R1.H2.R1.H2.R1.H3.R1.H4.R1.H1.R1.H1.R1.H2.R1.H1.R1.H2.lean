import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1aa15429815) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e22c4568a9)) (.fork (leaf 0xf617c2d84b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2744d88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c634c61883)) (.fork (leaf 0xd619431823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x11018f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5d64234)) (leaf 0x1ca2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10c15f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2444788b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x14227c48821) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4778b1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61b43582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1101c7)) (.fork (leaf 0x1ca1d432863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1a625c49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39863) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11d88a)) (leaf 0x1622a453889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da39462865)) (.fork (leaf 0xf21d432835) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762d459893)) (.fork (leaf 0xf616c2981b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d875) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c69853)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10f1c5)) (.fork (leaf 0x1c61cc33863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1a224446889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb9d6c236)) (leaf 0x1ca2b452825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x118a2f)) (.fork (leaf 0x10218428821) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e23c4580f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb1d5c2b6)) (leaf 0x14e29451883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742d81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61ac3182b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4d897) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1a432825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x79072)) (.fork (leaf 0x1aa25449815) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc2d7e23c)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2c45782f)) (.fork (leaf 0x1aa15422815) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1cc32835) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e22c456891)) (.fork (leaf 0x1b617c2d81b) (leaf 0x124818))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc70881)) (.fork (leaf 0x14224447889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c434831) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1ca2d4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822c4578ad)) (.fork (leaf 0xf617c2e85b) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467891)) (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4207c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842f821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6604c)) (.fork (leaf 0x16a2644a893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc0d7a2f2)) (leaf 0x1622b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d42a835) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1bc34867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2d81f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43282d) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12589a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21a432829) (leaf 0x133836))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba15426845)) (.fork (leaf 0x13a2544681d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda19431825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x13625449883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbcd722e2)) (leaf 0x10d1a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e22c457891)) (.fork (leaf 0xbe16c2984b) (leaf 0x123816))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43a839) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19416825)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xce19431843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11a804)) (leaf 0x1c62cc51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x13224444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61ac2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744a815) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc4581300)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1742a815) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4781f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822c456891)) (.fork (leaf 0xf617c2d81b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433829) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431823) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc778bf)) (.fork (leaf 0x11518f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c437851) (leaf 0x139842))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6d66234)) (leaf 0x1ca2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b21642a819) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21dc33837) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xee19c31847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1422744c821) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4768b1)) (.fork (leaf 0x2022043e841) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x17a2c4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de2fc5788f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea39452865)) (.fork (leaf 0xfa1d432855) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1a433863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x13e2744d893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762d459833)) (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x1a228448889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbbd702de)) (leaf 0x34c3985b0ae15029c43026))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 3 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1622bc54831)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x18e31461883)) (.fork (leaf 0xd619c32863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6585b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x16629c51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x18624c41803) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd219c32863)) (.fork (leaf 0x17e2844f897) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219422825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc357f2fc)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120810))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3b472865)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de33c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc217c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e22c456831)) (.fork (leaf 0xb614c2581b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc678af)) (.fork (leaf 0xf61cc3585b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe619c31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e478881)) (.fork (leaf 0x1a224447889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb8d6a236)) (leaf 0x1ca2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xf61742d853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1161bf)) (.fork (leaf 0x1021842e851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e27c4788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb0d5a2b2)) (leaf 0x1822844e821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742d855) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11e80c)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xc21642a819) (leaf 0x121892))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d893) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b859)) (.fork (leaf 0x1da1b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1181ef)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235462895)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c63847)) (.fork (leaf 0xea19431845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x13625c49883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbdd742e6)) (leaf 0x1111a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e22c457831)) (.fork (leaf 0xbe16c2981b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e42c839) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32849) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744d895) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac32863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f4768bd)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4d62234)) (leaf 0x15a2a4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d636c6588b)) (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11f80e)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1642a845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ca1d432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742681d) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1622b454831)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635469893)) (.fork (leaf 0xe21a433849) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x13a26c4681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431843) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x11218f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6565234)) (leaf 0x16a2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xf21642a819) (leaf 0xce595242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21dc39837) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde19c31827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x102145) (leaf 0xea1541a815)) (.fork (leaf 0x1b62744d88b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842f85d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1c22844e899) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722d44c839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x2022043f841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0xca18c22825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5702e)) (.fork (leaf 0x16626c49883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbf57723a)) (leaf 0x1622a452889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2844e81d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x16228448889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61d439863) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba56d236)) (leaf 0x15e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf61742d81b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b859) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x131832))) (.fork (.fork (leaf 0x101147) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023045f8b1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb255d2b8)) (leaf 0x16629451883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda14426845) (leaf 0x20238440861)) (.fork (leaf 0x1be2844f89b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1d434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744c895) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc357f23c)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc4782f)) (.fork (leaf 0x1aa1d42a815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x10d197) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13623c45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1622b448831)) (.fork (leaf 0xf616c2984b) (leaf 0x124898))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a433849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2844e88d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023f470881)) (.fork (leaf 0x16224447889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c428831) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8569236)) (leaf 0x16a2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1b617c2e85b) (leaf 0x122894))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1021842e859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc728e3)) (leaf 0x14227448821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x20220430841) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x6704e)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc157b2f4)) (leaf 0x1da2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xc21642a849) (leaf 0x121812))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0xea1942a835) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde13c1780f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744680d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0xda1942682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2581b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1121ef)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1b43582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda19426845)) (.fork (leaf 0x17a2744a81d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1b432863) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x16625449883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbd5732e4)) (leaf 0x1101a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1622bc48831)) (.fork (leaf 0xf617c2d853) (leaf 0x123896))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e434839) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212423809) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c631461883)) (.fork (leaf 0xce19431823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4561234)) (leaf 0x388590aa14c29051822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e634c59873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da39471865)) (.fork (leaf 0xea1cc32855) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822c456831)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10e1ed)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12223c46889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c436851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11b806)) (leaf 0x15a29451825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe1742d853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xce18c23827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822844e891) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043c841) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61bc35863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b232463889)) (.fork (leaf 0xea1b434865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61cc31853) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1da2f4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1d432835) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x12581a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021fc3d877) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d21a432849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x20230440841)) (.fork (leaf 0x17a2744a88d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b432863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x1a22c448889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61d439833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbc5712e0)) (leaf 0x34c3985b0a814e28843026))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822c457831)) (.fork (leaf 0x1b61742d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a859) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744d895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x19631461883)) (.fork (leaf 0xe619c32863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e27c4780f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb355f2bc)) (leaf 0x1c629c51883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e638c69873)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63897)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2844f88f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de2fc578a7)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x120890))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da394628a5)) (.fork (leaf 0xf21d432855) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644b889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19626c45883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x102a03) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744681d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10e1c5)) (.fork (leaf 0xe619c31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e470881)) (.fork (leaf 0x16224446889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb956b236)) (leaf 0x1ca2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2981b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1171bf)) (.fork (leaf 0x1021842c851) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x112a23)) (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb155b2b4)) (leaf 0x1c22844e821))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742d84d) (leaf 0x12689c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134838))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xba16c2a853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1a432845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11e88c)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1a433847) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1be35c678c7)) (.fork (leaf 0x14227c4c821) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235462855)) (.fork (leaf 0x1d61b435863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x17a2744681d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xea19431825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4f01e)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc31833) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d80a)) (leaf 0x15229c52889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b617c2d853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x13a26c4a81d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5563234)) (leaf 0x16a2a4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca1b432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x10e195) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143a15fcaf1048a0afa161caef130a2e9c4bf42c190ea2b9a125c24b15d90afe30485f4857b254c0ab42b595d60ad45af83b0856b0ed457540b381662b92152c5f115e10a5e1a8834b02a90a562848511010614f40ac429395c606642d681ce84cb0d74132413992fa04e44c1429182c2215c3e187ba851f0664295428d95ca0634151421384262b8a145ca99153a103a144c76b15b909ee31585ec84eb27544ee8afc84db18b45724269931a09a2135c3e907d60552125c24b12d609a64c8815a84cf1db456e426586aa0552131cae50c5602c414c425d96aa217a12dcaa7153217d212cc9351272055a12bcae505462d0c14f425581622b92128c91d15d5092e5768967027a25aa11ec1db04770f841ee815483b70d5c0ed423787760f040ac42359f2e3e9a0e8c1d11ba108be0e88dce845307446e6422383a2372a10fc1d11b9105ce0b98ce6841b05cc672420b82e6338a104c17319c1081e0b98cde833b067466c4205833a335a101c19d19a908060ce8cd283fb067466841a1834232ea0fcc1a1197107de0d08cb683eb068465a41f3834232ca0f8c1c318a507be0e18c5083d7070c62741e9838631320f2c1a3186106a60d48c2083c706a460f41ab8356304a0e5c1ab1821067e60181cb033e2fd20f0c1cb17e1077e56d86be83bb24dc57741db88e611820ecc8270f961fea0ebc12f15bd07466e280011b8d073e1078ae2839b28045018156838f07643fe403195d20de40188380835b1fec5c287f8834f30a461580a98df202a457641a58e0e2bba0d0ccaf02c232c20cecccd199e066e0cd8ae482ef32f459d8cbe82e7336c0b28cdc82131c9c57340ed99060424642400b801632546418c8502de002c0d781c3192a03b46218c5318ca002c64b8c7b18d905be62b8b3118b103b66428c8318722c9c61d400b839a03b40e18c55035e311c0d68c370352309c0bb8173033a06840d2816f00163e947d18bb68017002c5e2416f82de2f4a0d2c1a517b906860d08bea833b06745fd417382e6302a0bbc1a7183103b60e181af034606a40d58c6918d6315c62c8c531886311461c8c3b1866308460981c7033e05dc5f98bf517de2f8c0768be0838f300c5fe8bff0232071a0e6cc7f18d9072e0e58bdf02ba2f820e5c17717c5071e3bd8ade838731240b18c4a835f068c0d68c34834706bc0e181a3033e05dc6028c0717fe2fcc5fa8bef17c603ac5f041c3835630520d7c1a9184506b60d681ab034e305a0d6c1a9184906ae6068003181d06a660d815f1839069e0b981a3181105ce0ce817317f106760d0819d17d106860d281a117b506960d281a71f463e845da41a780162f0a0d2c16f17a1068e0b9819f17ed05ce0ce817317cd06760d0819d17b106860d081a31f423e7c5d941a380162f020d0c16f179d067e0b9817717c905ce0ce817317ad06760ce819f1f3e3e745d8419f80162efa0cec16f179905de0b98bd502ee06747cd8f99175906760058bba82ef05bc5e4417382e605dc7ce8f9b175d05de0058bbc82e72f2c0b7cad9178d002e56a8bb8801300245c1800a82db00245c0800a82d700245bf800a82d300245be800a82cf00245b9800a800f00245ab800a800b0014586800682cb0014585800682c70014584800680070014583800680030004582800282c30004581800282bf0004580800282bb000457f800282b72b6c56b8af882b32b6456a8af682af2b5c56d8af482ab2b5456c8af282a7002c568800882832b14005413f91da001a09ec8eb000d04ee47480068273239c003412991ca001a093c8e3000d049645e8002824322e4001411d916e000a08bc8b3001504563f1800682231f84003410f8fbe001a086c7b50005042e3d98002820b1c3c00341038dbe000a080c6db000503fe36b800681fb1b5400340fb8da6001a07cc6cf000d03de366800681eb1b2c00340f38d92001a078c68d000503be344800281db1a1c00140eb8d0a000a074c0070d060012073c0070d020012072c0070cfe0012071c0070cfa0012070c0070cf6001206dc0070cf2001206cc0030cee000206bc0030cea000206ac0030ce60002069c0030ce20002068c0030cde0002067c0030cda0002065c65f0011032631d8008818f18d400440c58b960022061c5c9001103062e28008817f170c00440bd894e002205dc4a3001102e61a28004816f0d0c00240b5867a0012053c33b0009029619c800481470cdc002409f860e000204ec305000102661818000812f0bf4000409185ea0022046c2f30011022e178800881130bbc0044087835e0012042c1ad0009020e0d4800481030694002407f8346001203ec1a1000901ee0cf800480f30674002407782ca000203ac163000101ce065800480e30324002406f818e0012036c0c5000901ae061800480d303040024067817e0012032c0bd0009013e05d8004809702e40024049811a0002022c08b0001010e0448000807f020c000403d80fe001201cc07d000900de03d8004806301e4002402f80ee0012016c075000900ae0398004805301bc002402780da0012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x134e0ae8032842b0854571437786ee2ba21a4c005069112c60b281b082d305a42e6421184222b8a257c19b15b61f5217dc1610f750a7614e8ae4853f0a7c572429b85362b92003c00705f50a861508ae4875f0ebc57544ad87022ba21bfc37f15d10dee1bd8ae8895705b455f43b7876e2baa1d6c3ad15d512a64c18aee894f25f457744a595062bc2251ca7d15e1128643a8ae6893f2a14578449995022bc2248ca7f15e104b60968ade825704ac56f448b8bde2bc2244c78d15bd12160af86e489071e4456f44818f0e2b7a23fc78f15bd11ee3c58ade889b21c457341f790da2b9a0f5c0090cc106ae2a1854715f505be0fb8add02de328c6368c99193632943ce8c85191231cc0d58c57021231620b7c44d03d632146418c6d18e605bc0d544779d160cdc746447190de2b9a236cae711120cf2235c0df01ba0552232c84b04d1116e57181bd0326073a22bcae3031a087410c44559a3a20bc68f445189820552098c13115bd101e2038c0083d707ac64642d785ae3daa227c2d71ed111360f58c8e834f069c61643e587ca30f21c6c2ab05522ba40ac8319071a0e02205c35706b60d342058a2888933d142de8f46888f16dc2d28afa878738e41e18e3a88873a2c4c98e8c887f2ba41bc80b506f510f641d823f02b610e60028158886f36ac0d18da8886b35fc6ad8d6286fb0df45744431913e21b2217c1990a6510b618e840e88570c74576442395ca0a8414c853300ca0e0a210c05f0d722b7a20fca3b0789085e10b8ae288372a6454e8aed063a142220cc46516c6117a209caeb069a12541d1441194a60184514440b94a62baa1d9c31d0c361422179c98f13162bf2175c937127609ee13d8af083df0c6429e850c83cb0c74303850883872ab40d7cae5054e0a820d1cae703460bac4518ae28347229c56f41a185e62bc20cec42113262bb20bbc3b315d505ce25e85890a1103b60ae8690801705dc2058173033a06a466581a103de079400581a3035e070c6558c99195a315c63680ed18b2326c615873715b903b66188c4501da316462b8c9b193230e461d81070ee22b7a076cc53188231446338c7b01da32420f2c1e518c231b463b41ef98da07bc63d8c93001632b2205cce919e505de6838d05081633d40bb440b8352331c102820d03f333a467841a983f2102c0f58c93035207bc63e440b995207ac6468c83190a329c64d8b35193107ae0d48c7718d906ae0cf8c5c8353067c0f28c62833f07ac2058411035206ac203819e8823069c617440b87ca30fa203c40b080e2b7c5fe86b917fd102e575840b080e2b7c5ff86b717f9102e5718bff00c62ff2203cbfd00be2ffa201cdb7000e36e2200cdf1000a37ca1ffcae91bfe0d6c70043fd87fa2b7c76284991d8d0ff676282f71d8d0fde79d83451e790b5e16b8f670c163d9216bc2d715e10fce7c3816d1f1107c67c780091f2107be0f28c6703e20f940d78c4283cb07bc1f981a703c90fce1f28c40834f069c56e43ef95de0fbc6f2832f1bc50fbe5758de311ba379214cc29915c90fa625a829487cf2b8c110805104250f9661c80b318750f6664c8c9b0f561e940ad43d59c66391c7248e391c7638b45b68e228797056c0b1815887931a643fe43c780020d4c189830a878b28bc5d08a2a876b1c5c34b8690876323cc47c846081ff2b8c40f83b101fe056a1d8cae30686044440f43ab87b60f440ac42b7856e0ac457d43a995ca06441b643a795e229f45d28a8285470a8c57243a58096019414043a395d608dc0ac839f80a60ad21cec9f913f6055a1cdcadf0f1604141ccc79702b50e3657482a705520ab40ac83cd071a2bea121c241048605521cbcae9070200c428885090172020c0ac40a3814605621cac5850b1a2bea1c9cb2305090e46154817f050d0e3e30982ad05050e365748585079e0e021c4c243011d018647888f702ad017e030805f15c50e162c584bf0a110e0e29e853f02b10dd6576896b173a25b2082cadf0f1604143c34373846e0dea1b7c96715d90db615482a080fb0a6414f807d06cf0aac0ac4351947e0c741bc4347934e26ac0ad43458b3a2ba21a1c81d15c50d0629f81810a19018603086bb15d50cfe3d687af15f90bf63768766841f21244228afc80f72b8c57582fd0b6a0bbc1d6820f014601ec0ac42bd92aa0af219ecae710b621ba19dcae705a221d219acae711120cd216bcf651ece0b5c54d8aec867322244374337933e266c0ad433595ce1c6444f88708667186c2074331967e0852196c3b115d50c8e6918d38864335bc1578d708613261c5c78980826704cc56f410b92de2bb2080c1010216055a15fc4bd057d048657788d902422612183c7c50f750c167a781691ea104d609a8ade86072224573412f95be2c9409741a588c62dbc22f40b38166069456f43019cba39c217fced302ce3b5217ccf7105f10bf657585b5076105ae0b58f7a85f305ac7bc42f793d62bba17ac4b705e10bce2fb8b510bd904563fb81150fe900d601a8ae885e32bc431582be85df2b8c2da821285db20a44168afc85b73c642a08f1a85b320143fb42d79eca18747b3416b9eea05ac7bb42d596e2119a167cadf0d6a0b3a168c85d10b6055a164c94f05910b3e56f889f0e321e1a166cae71112227c38c8870859325340ab421984322b8a163caa915562bf2162c50d16ba) (ReplayFast.packedGroup 6 0x1452094c50509ae04a407f465f897612e40aa465982aa090c32c44d1940a1344578465d82f2196e0ca84d48cb305e40d984d48caf294c514465586f62d6c1bf465382aa090c0b8433181522b72109cae30662084a25fca3b1465114625f84508ca306142cd831d0766193e5ba85068c8f226c43e85448c830c44271463f849e09340aa463995d200ec31c41938326135231ec4cf099a055231dc21d0442056231ccae9063a166c1bc461d8c0e17e2216caed0c3a2bb411d8473085918de5788a9513ee12421b4c36906d6055231ac9fd13fe055a319c9fd0c5b236428a431f863e2ba2313cae711021282310cf1d07c9185677a8f0e8c273bd478442239dce3aec11145a59d223a922cece651d0116667328e7a8b2b38fc72a458d9c2638a2201ce131c5d0ffe20183fe8b0f35d46c445859aea363a2c1c3db1abd15fe6a48d5e8af335246b24297852e34e20f9c1f31a2915d667d8d148ae307cc687456999f6343a2b0c49d1e3e1694783449d87fa169478543fd87fa12742ce8ee887fb0ff477b449d893a088c2cc8ebc893b10dc2ca8ea6886f10042c68e9288030fbc2c38e7c87df0fbc2c28e6687df087c2c18e56843f080421b8e408403078c2008e2a83c70fbc0f18201043e376a1f7c3ef1c29078e21e81e30afe368221ec3f70af2362a1fbc3f30aea35da1f9c3db0ae235821edc3db0ad2352a1edc2970ac234ea14bc207093a3492103c1f3040e34420f9c1fd03e633f2019c00f001a057402c829700650f2e1ed892712620f441e54307906a08e421e430582c227fc42d830683972abc3ee419f833e32240e583f7194107f60cf81fd07e6322a16bc30505ad170e18285c28b6f16dc2e1460f9e2e3caa305cf151e55180e78b8f288c033c5479445fd9dde3c0a2fdceef1e0117de758822e8beb3a2474f45f39d0e3a7a2f8ce891d3917be7438e9c8bdb397473945e99c6a392a2f3ce371c95176e71b8e4c8baf082c70f41d19b2a07422e9cd9703a1173e6b58d808b9b35b46c145cb9a8235522e4cd431aad002e0058d308b8f002c697419f8b8e067c62f45c798b631d20f8cf7f03e108367be81f0840b3dfc7c141f99efa3e0a0b7c16f1a3107860b78d16801705bc0058d1a8353078467f416f8b8e07e4106820502de06a466445c783c2340a2e2c1e11a0107c67c081f082d73dcc0b542d79ec60b5a2e1cf6105ad113e7af844e8b733d7422743059e720c122dbcf370609101e79a84068b673ccc20343e59e620f922d7cf2f07c9169677983fd8b3a3b92117cec3045d08a6760822885ff3afc17f83fd1d990bfe17f8eda8b3b16642ce8eb907fa3b222cec2ff1dad166675185959d1e163673c85879cc6161672985839c7a10de713840187de3842105cde1041508266ef82088407377410143ff9bb208021f7c21f07fe10046eb83ef1bcd10062008df487ff0ffc70141d19b4e07420facda503e907a66d181e88807367c0f1421f8afe087c2018d9d086e36b2201c4031b7515fe6c385799ae615d66ae85719a8e15a669b85619a421276686820783e633e20fecc9f039507ce1fb849d040e07f46608c9d03e512766748cea87ef321c1f9cc5b18e1069e5f781a6846b2fb40d341f1846a07c41f98f8c83e307c47ca4235846a0fdc1f98f8a87ef07c47c94305860a3d341fb8f42860b0c147ab4407880e3d2c1fb8f40880f0c147aa43e587ca3d241fb8f3e87cb0c147a9422f845e0ff4768422f85fe3b7a114c22907fa3b3a114c2ff1db9088e11183fd1d95088e17f8ed88417082c11183ef1bdd088e2008dfc84170ffc70542098412082c1f78dec841710046fd420987fe3822101c20304120fbc6f54209880237e2101c3ff1c0d0806100820307de37a2101c4011bed08061ff8e0483a3074410084371b6908062018dc283eb08bc0fa84371b6507d62018dc083d308a40f484371b6107a62018dbe83c7088c0f184371b5d078e2018dbc83c30784105816f198a080a0f0cce919dd072e0e58209040207d466141cb99d233b20d3c1e907ca069c0f181cb03c2101a1c0c69b15b90c2e75b847d1d690bde17b8adf093a2bac4f38aee8147000457483810062028c18543b580c2055c35783b480fb01f4572438982be02c41c4417182c206f40c9817088572a5c54e8a99085614422adc3c5145e16f4575455982c212ec0bd81708aaf20ac1e4441b94761f443fd4393952e106a1c8c2a902fe0e4c1c8455182ba0ed22a7c161060d0db6572818d06d91536000831309720c2a0b3c167134627d2004c009158d0bf656e871d05f9152e556828f15c915262d880090926192c330454795ba1da45c6826682db11e40b6858d0c8a195205ac0b5017214320d8c1650a7e063c10e8181036104ce57885f516e217c2097c12f026504e609c8aee8a8b21c457340cd82c603322a1c81f15c515062fa8af08a4717dc578452190422b8a28bc82315c5103e2078aec8a2b00044614505922e2baa281c16d0ca914063b38adc89ff1da456e44fd90e62b9a27dc86f15cd13e60b1871289e725b457644f1930a2bba276c97f15dd13ae4c38aee89cb25a457644e380020c2a270c96b15d9137e0b389f489bb248457544db923e2baa26cc91915d5135e48d8aea89ab05840b8440d881a2bb220bc41715d912ce0b384b2882b1054576408f82be023a1bcc37915d1))) (q (ReplayFast.packedGroup 6 0x2bc5724667804200645728367015e199a3f9c66715c91fc60368073050501a6034806f05051b5e41586d688cb347468f86c908c9109674584251d191fa664d8c99028e2b743958ade8fcf2a8425547e5873a232428a47e39c722db471d45a58b4a088a344caeb13b61a223f0c9c913811f7e2398aec8fbb2b9c0fb8b9309411e963d28adc8fb714fc0c8852e8cef096433b435b86b62ba23ecc0b702b101ae13f806b05091f5e6b18d788d0b16cc3ac868487ab0f5438447d58efa18ea1b3c2a906cd14ae1ef860d0bf1029e29580a70a651f46578862b048a04ca3e3c9451292055a18dc61b06360fa23dfc6b30f7b1a5c07647bb95d20df45ac837a8f731d6477e47b7832e14ba3dac6f302b51ece2d6852a8f6316b4299465b837a196a3d0c6ed1192055a3cfc33915cd1c3e3cf8ae685df0bdc4ef870f15bd01ee571807b15d62b8c02a85b5065a00f4177479f910213ea3cec85315322a1a3c4c78915c50dce574834f06e505ce18f817315d11e6e574831d072d1e6602887328ce302cc338479195ca0a84592829c842b2b8c10a8b17042d01ee02e807a8f1f05f4284478d85c62b923c5c0a502b11e26028878785c6073a3c0c1810a7e144a3bfc31102a91df60eb804f025508fe7118e451c1e163211ccd1d1a3e08e411f815887331e541cc477b95d20c742c483788eef2ba418b84ac831705d40c584d488431f3c51d87f480c7018c2108aea8ee716241d946fd9e0a18042db816b1e223c942d985b905f21bf23b8c7c50f8e18240b9432f91ba0cbc575476d84d61dae30486d88ed3068c150476795d20ddc5b2837e8ecb05940ad476395da2a6437a476195da1bc4272475f95ce1c94238467d846a19f224ec30b0892069c34d86c5093917de18585f68447112418582228c4308d431045af846a16ba1fec6c508920c2c0d3869b07fa3c3a17fc30b05fd171636285c487ff1a6c1ff41e38d8a1a6c0d381e31c5d080e34d820287ef1b140d383f71b1d082634d82088baf1a6c2eb41e18d8a07820d4c6c5035107ce0d386c503e505be362816e87df069c34d86c507de39ea100c6c50d36069c10045838d8a069c2c143f38d8a069c1f94401834e1a6c3628400843f069c362869b043e39522b8c1a70d8a15c221ec6c5034e10f23aec1a70d8a0fdc6c442978d8a069c14b42078d8a069c10341fd8d8a069c0fe419f8d8a069c0cf43db8d8a069c1ed8d648b97002c2e545c9801617222dbc2350b6d0b5e11a82d68b8708d42e14407846a101a2d9c2350b6517f622485fc8bf711242fd4229861608a2117c30b1d6608ba3adc4491dd51d662248eec892f1c74390815685cf18bc2d4849705ce192c0f547558e3a1c840e64753832e13523a2c8830e891d460ac83830636142a218c43115cd1d3e0ac83830632142a3a6c19905411d2e1908d7c8e8f28d451c8afc87372b7c07186a707351cd62ab869910561cd2259c71309662bea3a2c89f10f11d0e4e884aa8e7f1ff439acb970fed1cce1088b4904311cc671c83cb1c751cbe0d18ae5048a095a396c35306b20552395cc9b0f3a3262394c69711221fd2393c1a70d8a081c191829708aa342a38ac9f7093d1c4e1de83bf15f51c464ed89c08e1f2bac15582a90746102611b8329076d02a618f840901520dba360c6c115dd1c360cc82168e172b9c22684a10e5a0b42384ce2515d6391c72483c31c5a1c1e7068e168df7390c72283c31c1a1632372c16b0b720be437e467f91122b722e3c2f713b60692005c6c50b8e19fc68482250df6002a33fc1e1001508961128cf488933b842688ee2846b11245758f470cfe1b920d3c1a7070208d2185c30b15d11bfe2438adc8dfb3e140f846fb835205ba09ec5ab0b01049e09e812709e116fe2df85ad14591be63cc879b15f91bd6576831f0dee0dba378cb8d02151bbe09f813b09c91aa656f815b0d520e6a375caeb15c6294c35a81288dd316b42c046e594a62b8a371c3451459136e57586df15c6066426d84dd084216fc0e746e1862a1b7236fcaeb14a61ad428246dd8656138a243c6dd090e2ba236ec9d315d91b6e01d84d28db318ac2fc40099556002236bc82702b51b5605982988da70b6c79246d19e1a3c82367cd1d0466347a366c4551a1615a20cfcc6d033d1b2e7218e171c591b2668e88431a3d089668e82251a3d1b1e34387f68d8b32fc0c38cbc86130c24577452f8a5e2d7c29946c193221c0c25446bf83f2083235ecd1d1076347a35dc6090bf10d1e74583471d191ae60c2850e8013293c00446b18b7e2b8a26bc36506be0552128caeb09ae2e7c12846a39cfe1a867308e688d3f347441a8d1e8d3b0144108469b9ba60c7c6ea467b8a7619ea34ac7bd05f51a4617d815682d308c40b4468f9d063a6207bc0e301b603dc07f468d892a2b7a345c0bf15f51a2646b84dc81f31fd407c87fa8d0f28dc51e8afc8cf319e457546859dfa1a0e7888f248d0306740ac467f9e8a16fc7a3467d8b6e16cc0b585b903f20be4106467b8a722bea33cc679173e2bac3558a5304a119e657586ab14a6135a33bc6ef090919d629c85a70a6519ce000815689d72bbc134815b11ae13aa338c6eb090919be2418b8f08f5122656f87950e061222336c60d091519ae44488788cd324bc4958afc8ccf0a7459f829e8ccb03b40ab466383720552330c8c711a6) (q (ReplayFast.packedGroup 6 0x27dc54a8a3314220dba311c609048e2b941b3828505960b4c31188c104d5188e2fc84690c52188c05e8afa92bf216c42e80611465256605f85670aba06142864047895a121c574804706f91a2e479868a92ab061430485128a472554572404d809a134a245caf10a462d4c24549558ace15ac178495395be125422f495188c22cbc23448139092204a439c6ab10e500ce0aa846b007600ca4a5c17b09a9252601d88b48dcb0614304850882870b7c0a1883c8dbf279436f46a988d6117a345c9c90e4a1c42332cadf0e32279424486a881d7055c24b86b301d6199210fc50d0d16031e28480c70a19080649483e311f208042ca8939043d161649785c30dc90fde49488f91a8a0fcc2c283f7064235624a2ca3b1455250e2de85ad1451250649488f90ae20c8c1128296927f16140f4493d83360d0a3d1c49917561e8a49dc08702b124e671187e31c4924be7b686b11edd0f8e72783e31c9e2bbc49d8e5087c72bb41f18e508b9324a469f85c8886b35a421a42bb82121c6434681a481df0aec57240eb81de03ac57488450b360df2496c17b032524ae576893313921382494cd33048e34d23a5cae51ab6359c3a54247848e2b92492c0d115d61acc48349238a222cf42864037806e0562490c46b15bd1a1674c868491eb1ee478848ef91de23d40ab46638376198a48bc391122d247e2c6891d8b0e0ffa48dc31d0c0e1442023c0470a01246618e84ac8e471c8c47a87be922f0d9c0ac80a1050d244e18e8506921f35141908d4d0fad243649b8aee91cf1c9447347c782ae1f1c28a4907905a0942481c3ed08bd1f7e42b8947126e1f7c233417182fa05c247fc8f915be320c395820691f70d9c15141fd91f207f456e48f998ae042462c473d9a9e358c39e48ed8eb638c2342c8310d091ae62c586b891d7213c428815691d3060c14041fd83fa067c3958c8491cf222422647a195da1d843d0837491cb06f40df826a91c706ec0dc826a91c300b401c837c91bf00ac013837c91bb0c640f78b3d0a212126237884891b72b9c441847091a72b9c429847091a338e41d58e3a919f07a46bc8d8c919b38e43778e3a9197200c77c48bd917a128a0f2c4b703c906060c0853f0a0d230e0bd850880db103c03684169183065c2ac41e98eb207a21ffc75907fd07d63ac81f48ba71d642e941d18eb20742100c7590401087e3ac821e917f186c0c2850716ea142245ecb9b093d22ee54486f89173197c1c182c4916f294c51943b195d20f7c23983b0916b037c02b84d28093010c024829887ab38cc1ea48b395c61ad41a148b193f62072457c1830a7e143a456c9fb083d22ae1a28a0709a21422454c25703461512407cae30d56203a453cd1d1096347a451ce39126238ea39ec3211af11cee39e873b0e7d1816302850289b31aac49884d8913b14743c844eb8d8213aa3dac7b515d9226e379800502b5020e0418510912f1c1424047b58f6a092a42acaed131a2152449c06f053d1ece0cc87b2911b0ab41538afa9117005c008826a910f2b9415481910f2122162d5855a90fb2bac1db8b1902ed21ee43d8899094119e657585bb00ba0eb207bc0f70cf121e62de855d145d0a3e2dd828e8f472bc442b84a282cf1e8c0b347599b361f946cc416f8eb205bc43b8d1282df05bc69548779a3a347c6858b4d1a111686574804701de0df42d085911455022e13f808b050121d612084cb0ea50c9e19384e28de32a24378428f8c560a3a439caeb149a24b426c42bf857e2bc2438cae3036e073a437c9f705a22a1a436c6ed090921a657784a7174613b23f8c2f713b611a2034c15906ce028403487f100960332431cae908e60c740184029805200dc108486189c211f4574485f8e3221e242cca531465018e41387cd0ff5017e031805f15bd0cbe1978aee908b2114076485792a22bba42ac8cb0ec1213603087be909311e457d48478306141a20acaed082a2c8c20b4845808e2ba22e6c5cd1ab6359a2fec61f152a1f422fdc10909f50bbe4ed82ee845f08bc2fe4203845e17ea0f4c1e9040507860f08d2a8eb305bc69645fd8eb217f217fc7591dfd082e17f8e911d550826104869b04163882412c2091c391d6e1048e1a85ff0bfc3ad42299d5e08a20e3c381038d1ac63188ae48b7b16f45758a570d611f9644b8adc8ecb0054412474581ae1f9233bc0d50ced1cce06c8a0100c20c7c28a46e38e321d12370c5890dc510b654c842c86bf0d7c1ee86e082e723240b9471595ca18c43a646f18e2a2bc21cdc0e107351b762c48345078918ce4a686328cbb06cc32e46478c8e2b9a217c62b085d0d861b086dc8d5b1ab42a846ef924e0eac49887648cb7132c32d413f8e662b8a004c9e3001104ee09d8aed027e1bc4377483f909e1f0c17d46558caa2ba22bac5c50ae920f656f80af0261208e1a28822907323f447d8156906f132426581549067214c24846dd89921b72418cead045120b60308aea904b18f436e48238a721442410c9f7152a127a40fc38106f1108634b8420903b1f2417d48138e2612b2407c82b0a411a563e986948987130c26281548d271a4c076410982122b722fbc5f70bf520361b387908d6f383c70b4425884a2bbc2218aec80c7018c35b8ae290172b7c0988b190269012e02580650505201e74a88038eb63aa417f47f98042006422681a300fa) (ReplayFast.packedGroup 6 0x39a42d88e431c761fe4377421f95c6209c2d485670aba15b42b7856b0b7a1d143ac8187021e142428685170c2e146428e851b03461354271846b08be123c0d7821e8eb306b4510849e8e8b2b8c19a8ade8e4f134c0aa471195c60cd237ecaef126e2bac3758ae31476018c39a8a950ac21bf42398ae88dfb254419a8ade8de7159c2ae856d0ade15ac37440cb8196222457340cb808e1bcc57186a70ace15742b580cb15de24dc51d80630e6a2a542b0852b0c562b92065c60901961aea37dc4730f351bce2ae85670ada15bc2b586e88dd723cc38846cb819e213207dc4e10496262c4c786990d4a1dbc51b8a3d0f4e03ec57e88a115cd1b161cc85468d7f2bc430480cb0a811a9e572856b0ace0bc2352c82b0d321fda311cd090c462b8a34dce2515d62ba470783c30d95118624389c908c11a4e4e485008c4715c4311468b8e321c944a9467d8d6603b2336c4871392118a316c8c90c5919962038584817b17bc05e85f70c0101360268aea81df03bc0ac462386461152308ce2515d6386471686fa8b7324cc34540bd9c4638641ea8e2d02da08fc73680bc8ac321543da410d906a20ec0ad410395be2bac081810d1165148e0bc8874886f2b9421b89510f2211e4237888c890718c4315849e886f065c294843689032b7c44f8664886f138c235439b87320e6c3538b8f09050d0e41c89df138104a65718aeb0d6a227c4f283430252043403043e38d4a0b3e3498156817b3a0c2d88e991cd202f2081cadf15d6279457186b50902040c026c061009903ee07980fb0a8509b657883df0cd909860b1815a83cf064425841db944e12420b9c1850445041641781e6809b2bac57186b513ca04143754035806a0132075ce6b1cfd032e28c85108193249c0ad4047808e2b9a060cc990fd223840ac40bf8d66211205ece7f10623a543dc88031e223be47928f0d0b863c840b584070d7e02ee2dc82f881732ba405c8849095902e6060884915f602f423440478aba159c2918185044615b402381090ad61c6456f81dd0eaa15bc05c88530f3a12441368ae515d202ec4aa40b995d215742b38523030a088c2b68047021215ac38c8adf03ba1d542b780cb15de02e437983310a462b942ae8567030a088c0648047048e15b438c8adf03ba1d542de80eb0ace15742b68955017e0b3a075c49f0c6216ac2d680eb04c1032e1c68a870922144c1368ae5017721d428e853d048a1db43c883670076237c26940b995de148c572855d0ace061411180c9008e1c84168885b048e1c6456f81dd0eaa1c741f18ae90aba159c2918185044602ec023872105a215b42b581dd0e4a15bc304895507be05cc05f836f090e12b40188379017200ec31140bb8a462b94023872105a2091c2b681090ad61c6456f81dd0e4a1d540c285670aba118422f81db090e02ec23c80cb06de2324372850d12b2087c24f888d05be18c428e82a087c7127c31885ab15d6018446c874504c31434284851d04c21e42111c61f152a1422064c0470e322b7c29181850e421c743aa81dd048e216c16882230a462b94023885b048e077438e81850ace15743048955017e0322111caef15ca159c2ae856d0b56168c2d48aeb0192018446c861f0c2e18443a2849f01121434318889c808f011c441852310a613ea023c523008e24dc57741a787c623e4494875904461a6c0d386c5086e3a9224ec92f0df9112649488f90e4d0f96497867c861724a447c83e30eb2127211ac3e3125223e43ac82350d8a1124185869b034e15841f243fd87c624a447c875907f916561f1859483c724a447c875903c517b61f185ec86030f8c18041f391f207ca1f7c3e311f224a43ac83ee8b0723e4494858287e723e449483f288030f8c49488f90eb210022b8c8f90ae110f647c892908791d7647c89290eb90a5e47c8929052d081e47c8206833f23e40cf432392520c8a1edc92911f20f6a2e5c9290b95002e494800b1a82355a0b5c92f02d50be649782f88b630f8c72c4405925234fa13fc9291a7905b61f18e5a808f168c023888881932ba42b3855d0ada16f42848513050a09fc0b680ff019202241988405090e16c441688c0808f011c577438d8c3e182424840ff895a00c405c836681130a9c574884900620e32023c0470de60cc4291847115ca091c0c285670aba15b42de8089059e16b4075850d018e146428e834101fd1efe3df81cc86830aac15380b481ff1da422640eb95c6216c42e8aeb00c227dc54a849f14662aac5548a39142218cc16880eb124a1acc4938669113203fa167c2470c122554140808b01920aac05acae90b520e0c42480308113159c2ae856d0ade15ac09e40478a4606142b3855d0ada15bc2de8047011215b42ae8ae90a4606142b3856f0ad61b944aa80b5059e121c1bc803b15ca091443a876c859f2a544fb8ae90aba15b42de850107020de4239847908de0dbc1ba8a1112be2a1c136897312f216b42d4867b0a3a2b9457182a7048a1e4416740b58b562baa044c5ab0b5a16a45758ae308e2091c42d885d00c22b940448487139e274401880b513ee2a54519849f146a258416340b5868202d4286815906ce146428e81630f221da44b18ade81132ba4280838106f211cc23c846f0b7a091c42d885d00c22304286821f0a32147416581af0112079a4b1c9e50dd5258644c844c9183)))) (q (q (ReplayFast.packedGroup 6 0x1f8e058812a8987130c2aac3590aa91ed604d838881570934127872c811f0374055808e8edb1db440147a793a21f9a0dac1b5036605523aec75d07fd15560da89488aa715542a981588f1f23cc51444c387d6130a23ec29900ca0a8216ac47d05aa19b2261c26b098609b23b8cd79127d050e0a18ade8dfb0f7c37e473d9ab61cf23b7c8df11c204ba1e6c3cd06cd1db674a87599cea39fa026cae315be227c026439b95be038c1cd471b864615e22c3c5830642161a1a1c9c90e360d0a3a2c4a1172a13ea2d8ce450b611c9e0d184a08e230b7c33d46fd88e6119a372c72d0db5113e64d814d19310be616b85af02d6113c10282f903e10546441849709f5053e64c814f02a10ae637283fe81df35bc6b882b901dd09b60d9826c8de70b8c09546ef91e61842376c05103ad1bae17f8f1083bf017c0ef4239924e0f441ff82390dcb15742c346c79c1e2ba45758e250786043a35fc69f0e61032671c8e3b1146032211fc5b10fc608fa353ce2d0b511a6e08481f685bb17d474c85f710621ee424e41af95ca0b740d744799b2207d20d0c63d03410fce321847907e5047608e87608d1312dc1c18954873b0e7451746839a4e09fa308ca2d175228a2302c3bb0eed172625b86e482f305e43a94307860e347a2d4ce430b610f361e6888c8b4739a473f434987760d222cacb4f053515be1408b37050515b61918d4e8acf22ac516455d864615fa294c44f05f1147648f8594853b24f414e45198c2216c2275c88311a508e668e8d1f0472058c08644d5848a2b9222fc00507b110f673f880683d336340f4409382b208dc1a4408f8126023a21bc5b30b0905460a88afa87b70f6c57443f795d20d3440943f385a618121f2c69b0b610f6e2568b1506fd0ed630481850b36130c2844341887a0ffa19dc59b0dc90c0e30087b90d060f92176c2ed15d50bf64fb84be85db249c344426d849a24b20eec6090f1d076e1e18e0c809b2b7c5718aeb009a1ad44f28896821f16342ca40f995e22a6441940bd88c606944304089830e03e2023c0bd15e2159c2b5804707da06843158ae4808f15ac2b6856f0ace157402386e915c5011e05e8af1008e09145724047808e15ac05e85670aba1afc2fe8ae4808f02f45788047048a2b92023c56b017a2b9c2b3855d04da1afc02385bd01121c8438e839d147628cc181873500c62bbc2b085ab0e821fd457587c500c102f60238ae70b5616b457180890eaa383c67a81a902de17242028d091a261154693827f1aa6173438c8c85033e15a41918d4f086a174c2eb856b0ada1c9456f81dd1d42222471185a90b46159c2ae8ae51ab60c8439e8d9303ea1d6c71885db1b0a36340f48e1707aa05b42f680bd01122b9c0ee85bd008e16ac57585ad15c61d54574871d11121c8451d8a95097e23c4087806103b60cec2a78771044502f6778892305b63c1428c851d01721e44123824505823d6424881a315320a6c6a280af0afe0e0c2c3886307fe397c5778e75088602f2111c8010359083e573885309f504ee107884102b50226044855d0ada121c018813b0d4d087e057815883870bb4363413b95ce222427d885d048e11b42b3855d0b7a16ac2d68aeb15c601843658335039a2b7c25f8923070614643fc410f8b7a289c511895f15cd042e71c86691c7503ee34c87970a8d032e063815681730ab415380b915d1031e0ae83b48173212407f40898112222457340898112091c27d40898112222457340b5830e1fea044caef011202e42d185ab15d6011c06380cb0aba159c491851d0a7614642b68ae501f61e4415382ab016903ee19a8ade81971a9c02389370aba15b42de8a3b0e6a2a542b08b6f103e1fd43e289f715ce12fc17e8060818f159c2ae856d00c6248c28c851d0a76168c572833515be0d043c840639476018a05cc5670aba15b42b7856b0dd22b8a044c08911122b9a044c0470de62b8c3538aef126e159c2ae856d0ad616f42d585a30b522bac37586fd0112155c415880f0d56061c2a1819b0a12143406381a30c2e14640d780b88113032c37986a715de16ac57589370dd615ac2b6855d008e1bf40878ae30ace070c07d861f0446144428c821f15be02244a840fb95de1bcc571856b0ada011c35385ab0dfa032c57589370dd6043c0e182690b7a126419a8adf12a22ba423980fb0f6a042c376813b118a24941688ae6843f2bbc4f284ea83871a9c49b85ab15d61bac2b3855d0ada15ac358833515be25440e1808995ca16a42d185670aba15b459e851115d214ec28e847901121e420e1cae50b52168c284850d018e185c28e80890f21043e16d8ef11d4216ac7118aeb0b52168c0238cf5035205bc2e484051a12344c57184551a4e09fc6a985cd1eb22bbc22186a7126e39d42b3855d0ada15bc2b580e502ca209c10f8ae3104e1ac4572871115be25441ed8ae3104e16f40c3810f0a12143406385170c2e14740d181c301710f6e3fe8ae9070211e42378437111a117c3c888a9032e14a4058811f09c61c9a10fc21f0c3e2a6411185111a8a061c0e38f050a3214f46a6837d018210d45748e0f06f2174c23985d71cbe31b43a283db066a2b8a1edcc8507b60fcc6bd8d9307ee07d40f4875b1c2e38c41ea8e2d0bb605b41808e6d0bde3a0c2fb8e990c0220c43dc8f111e4a16142038f211e1a3be44018e951cfe) (q (ReplayFast.packedGroup 6 0x342c3958937096a0b6c7828f5912be14e405c8257027202cc77884a9040608a42328e95040203aa497c58915d1230656e83388cd70aac1b383830652257a286c89f0cd500de25a810911822b9456f849500ba0b8c2648af115de24dc3be812f02e200fc2da819912d20cac1948037030624a429f892f0d621524286496992be0ee401c8382925f162457448c18e322b72438c48712a1020e0418508899312f42da864d099216042c48ae88d832b7c02e872703ad14de1948536899312f432688e50c1224bc36c8ae488b7222446043958922127c123871483272bbc56f849500ba2bc454a85b5126e2b940cc82e30326134426584c90922120c123866706da00dc11b83290771064e5788a95126e00fc4fb8adf15ca0b8c172819900ba222457885b50922127c24182470e2a152c0538667035e0a641b682ad0656217c0588037046e0e54042819308b6086c0c3882f0ff90e561c0837d0ece11bc1ca413b848e1e7a09ccaf1152a2bbc57281990e3222243d388710a961a5c4b089550c8e1cfc15188a501662bbc36084a90272263c4c5813b05e5095612a829892930b44248492793b623bc4e047a794821e9a465c32907760ee2438cae515e21ecc2a584830932217431a485f836e1ca631d821a8d8b0b8c22d44f7866a342a191cadd0e32222408a832289eb062c274c32902b11066394815686472b7444486c4807f0d8c01f4171848205c2118c155048605c2022c88912c9010e444885e807f12d4574831316b60c6456e888915ca13a45788aef09ee232c2748aef15ca2b7427b8ef115d20c7472f831918da07f42e2888915e224dc18f871901f6258447c824710a6216c42e8d451ab6361419a8d0b1a26252448781e9064613a45788add11122ba45ad8aef11f2214c57284f70c3e22bc533824702e2217442d896106260c6449b833512ce25ac189817112ce2bbc1728199063216d41a1857d007e0a9c15582ad06ce08dc02a813f046200bc4248654807f095c059803f008a010c140841909ea0bdc4b4895e86471d8413482db0d92342c1908d5b15ba0f0c5788aef126e39d47ac85b51e0a06641918cf5036e21c4493805f0c1e120a465c8cb048e21740b88adf05c62bc4577893712de0aa4457828d0e2a187c058849f12da05524b7c199006d232e5788937033225bc0cc861f115e232c27d496f893218c449488cb09f525b60ae81cc806f2b7c171805d0b6a1254235803691972b7c171805d0b6a042424a80378fc6075c3be80370435183e0e68a270aa10c8e2218c6d03fa17140b78d511ace35f400585cf08f2082441285e7060217bc56e8569064615fc48e8e1907aa10147418e99040608a474a8e7f1cd216a47078402845308a43dc8f110c1e3c942c284071e420d0c7868ea1119525ae149805506ce0564056825692d30cbc4344967810a055402d829289ef2bc449b84f703321ec4358854892cb125c27d4963845605624b0c1a312a9208602a832c8a93208457842e58c5e0b942a4495f833214c24acc7270255255644487190a89254e16d8f2085630ac4389492582b208dc02a83b88da30b8c149465d9e0a0b6c3684085837e249203fc07f010a0852124c2490cb9252636682250d0524f641c89c0844f089c258493595ca18ac0cc82988e9b2b94315874c9263220447584fa925f091457247d78fae07a2366c5750d061b3413f492d865e129a494c18f0a7e14ba493cae503320a84149805506cd1f8e56f81bf037a055423587e289d312f427446a9892a1aa2274c64d06c616d449388e509d21602493cae50c9a091430486d889d32b942da84e9085d24960de8154923f214c44088f8903b2a943e4881d0dee220c0cd825d054123e627d8b950941237e44188c18e4a13ea2a9cd7903e9053664d8c99029a1fa42a9814e915707f445548b39c8e05b2455c5750d05159e2b38a288d4f2bac71283c30d4d20ce11d88329153125c46d4205840a07c2295c2450a55053e0a78c9a873703841cd48a39d2a08a244ec8251c61148e74b8228867f326c19f8c98837306e4291489780b2134a106caeb0d5624c412841f983f2083243ccae710a6220c3af42399c1e2ba42d485b11c7238ec11c858c8c5b27e431640f781ee2b8a426c19f0ad121067238404907739d42cc483587be20ce239895084f709ac13d482d9d0a3a6217ccf2105f11f4625b86090fa1204e429875511b5203e572862b048a1f4413787908ff7146c491426395ca15540aa824f849e098a1e9c60d0fa10f3644683d307991f9e30f87608ba7008403ec0af00f9098e57282e304c50cee25b833a860f0c1c68e410d9a3a043468f443785fe3c4416d8f250c1e10da27cc15b04d213e21f1c721019e0f8a16ac9c905a908262e9820883a3074410445d78ba6175a2f6c1d10bad08160b5820483f305ac0fc416d82da17b23d1c16d1cdd10160b68e6c83c30784202416f82de10120facd9303e909fe694827e8d1704243454179848205e207dc0fb15b918b649a862c8d97034436542bb8e4a0aea36fc6df15d51d963d18af08e7b033c49244d989b22baa33bc0cf0ced1cce00887648b3f035c399431b8042007418d426d898a09b21f9c59f07e5059e4e781668d0b0d1443c41c7830e071a1afc4b906bd161e39e8ae487ff161c1ff42cf9d061a12035c7e500d503ce24b80f3059d) (ReplayFast.packedGroup 6 0x15f42b586450c960d5c5728007021211147968ae70afa15ac2b1857315ca02845918285064a02041428f2d06ae11cc572807500f211ac1878311006201a2040c08103460b8c34d8ae310b61362040c0a116460a141928109054604640e784d908d9001e1c78283050e183416880071e5a134c08486ca800f2bac0038aeb1e5a01d44af846a800f001c16f811b0101001e5758ae50546041c08c80af065a1c4c003823680831f7c24a8aeb0f6a02dc796835715da11cc15582a9079a05fc796835715da11cc0b0888914761f1417d838100821fd217dcf2d06ae1eea0bfc497042502de19b80b709da27dc573816110b61dfc3ee860d050a01a40c3817f11120bec400841a89db055c24b86ca80832bb401d804102aa0d9c1888641014a1052109c15700c2084c02f84ed01d9084e05b837b02b20e0401780ed0d66084a276c38106f50206389832c800f020400344d982ae1b2a192c0dd1e5a0d5c575832509b2042457381a30a8a222226cc2a302320fbc07583ad09ea11aa192caeb00ea01e411b832489a72b9457182e30da2046412b433792ee3cb2062c7e515ba25344a38f2d06ae215c49b8aed08e625442be85630ae619143258ae5174e03144bc87df0232046c12b40c5818a1f947968ae70afa17ec222810905a21b2c796835707de21d423540c58fbe0bdc247849515d6294c05b80c51e5a15f443a40c58efe05640b280c515ce25340ae84d30db60b2416883810fba11c4182886710021cfa062c1550622190420a84ad065e136419b84ed01660564572888704ae189428f82df15f603140f3477f806200d43bf49798246047c12b40b795da0c5c3bb80b7082925de5728ae305c61b4408f825692df0e0c491496d95be125402e877c858b12d433d82c48a071914281496b81420a0213ec0a104f90c3e187832692d30cdc161496382b218ec11981ac92bf0c441b049598b221eea0d7cae5048a06ba04cc3150132028a0fbc44d173207da4a9cb4504212516084872508cd183e57585bb00ba183c33c494193ee251239ac8890e6923ee47d8ae492332ba42c48918925f3d6407d454d86561532487c63d11c30ca414748c19d0a17d42fb86010b6e081405d85b31e4a3c443dc88310f6f1d6474d460d8c3e1834252478d85c62b923bac999133a2bf23aec62b0f6d0fbe57585ab06560eb20d3c3ef0b4a069c2218e60811b02340ac430d861a0c9a380c15906320a52313c53d11b9188657388530c4d184e30986208de712a40f446cf8a5218544a985ae8d9b3a5c40143d795ca0b8c38a432590fa0cb4029805902b20c940aa43cf910e0e8a1e6c2a905560f341e783d702b108765758887042f056411b832910f9063610e818d042d1b1603683968d73214c0ab86350f921a42179c89911420bca335c2cb05090e160c28384807f00fc57845b595c616d402e86c48c1f2d841d74587905e08ac571458595be055423580590ef915be1c181e782b20d9c0f3454b869a2ba2264c7e9089e05620f6cd1d054a07b43be44a983fa171468986830b0d12162d9858488cb2b8c10b80a70c7510de51d8a2a87ab356c3ae438795be02c4379436982aa0da445a42e5896a0e0c35c423188a208c2170c70109090a9668e8d1f08aa2b8c3678962845302cc3c1812a83272b940aa8243032e0a820a4cae908e61dea09cc24710a615ba08acadf070619ec02882e10292075a07dcf05086d03ae00c801b003a104a05cc65d080d02b633185910b0100de1b18036807f18ac152403789922bc401b803f09a203e449b8aee807f13245788037110200fc107408d87060ca429a403f89922bc401b8853110200fc0848add0e322b7c02e849515d21624360895911c2013c1c181931245012e0c1853f0a1500de0258adf099200dc3c6803f15ba2224574819315d2162424a85b5096a248c27d85390a7a14fc572824705ca066405c813904ae02bc492404b806e1324578803f0b6a12d457282e503322bbc49b8add1182091c42e80ad15d216242c08961066a1914149821700be0154307866b08461c5412b83950c4a152430f8923052a14e4025808d07ed02b62648af1006e2b94460824715ba12d4577819905ca00fc2da8961125e02b4318854b02721ec2056c4c9006e12d457288c1036e2bc456e888901f624bc4b0885d048e2bbc49b819905ca00fc056832f061209a409c89230bfa127c31a8a070d2e0452056c0ad15ca2bbc2218e750642351463681fd0b8a05bc6a884c915e200dc4608d5b1ace35f46c28479036e33d4366890f03d220942da8e0f1c2e0f542e585cd04122ba41e185e702da17bc56e8889125e0cd4685854512c2217442d82470e560b9401f82f7092a320c4a0857f123a100c2d480eb065e0e1c43484ad06fa1dd4243838109fd02b625a8ae515de110c73a83211a8a31b40fe85c502de35442648af1006e23046ad8d671afa361423c81b719ea1b3448781e9104a16d47078e1707aa172c2e6820915d20f0c2f3816d0bde2b74444892f066a342c2a2896110ba216c123872b05ca00fc4af85390a7a14fc05c892504ae02b40578085190600044a082d10afe1a5c48e854708061de42d480ea827314e405c851f054103ae57784431cea0c846a281fd0b8a05bc6a88d5b1ace35f46c2847919ea1b3448781e9104a383c70b83d50f463a0c74c8af1066a))) (q (ReplayFast.packedGroup 6 0x182425b8245007d17e650083c48b63193426385f88b1b16a42d889390b19230e571805d0b761e1a45dc2d703f122a657382bb110613ea30ccaed126e1d8a281c32b051d0ed65738335006e2b8a189c01506260ed2199c8eb15cd026e576809b066504fe0178027027d11d630c82d308ea140a453c3570c9a1602021c85b113e010a44acae710b610c23d2cc9b19321fa43d288cc911f0abc572487b8b7a16b430848758b362bb418e88c308e60c5411d86c490db28ec0d641cf92a6073a0edce2515d6176c2f481db0eb5219e18c815880d301a41ed40c79402073450180c68f271ad43c942558d620952425c9f707891f4657584950fa120ee5718d0908aa138a410c74b08f11a4e56e87250d25207635885d90945188e311857e8fc321fc4478afc84e309c403c47d58d2e1cfa3bac7751d15041e194853d020d092626782488bcf182425b85408bb7176c2f389391c6115a60fe85688f2727943c9478795c606643c3476592661f820fdc1fb0fa9138e68986828427243424140d981a2035406c885b04250d561aa84e28bbb1ac442b85dd0ec90a763f9829c8d271a4c56e428385062ba2409c8dd06cd203e52988f3145904f61a7813c8f8f235446387c6883b359c6be4145828a107406640fb845e201c07d4261914e09823edcd4506420d023e9ca3b145d1e2e35884a28e1338944128e310bb61c2418084051d0617d42fb86011d3220c43dc8f111e4a16cc16b81f90a5216bc7908f0d1df2200c74a878b1cfd1f46575832b0cf11a8622186a084f709ec57847c195d608dc2dd88210811170611b832902ed07ae2e081ea895728e444789cd151e12aa3d3ca4b146a28ba3cfc8f30cad1e5e02f85bd1036073a3c5ce170f15160e2c18321127d19be3378ade862f0c5c1ed46d18da22bc23c5c6a71cd11dd63ba8e8c80d30eec1e080688eff2a3455484988ef707345144779858e1a1c5258a2e827b162409e4777838e0de222fc7e90d92117c15246e98b121ba23b5c3450b1228ba1bfc02f06fd1d4e30f8607072513fe256848706fa0e0427f47058e0a21b238bcae50332108a076c8fd01d91c560be875286d7131c1b5470d95de39d42218e7f1d323a544188803045e03ea385c33915cd129657181bf00ae1292379c02100462bac1a78237065216ac43e46db83760d7436d461d830e06143fa407b87be1872037c07b15d5013e027806f0535098636482610549159e4798a530acd1b464fb86d08dcf11dc00180788dc72594573436b8b220d3c09e403586d600d2368ca97072502b61ab80ac88a30554228894a8d3718ac25b87da881310240ac46918e2a129a2cac01f0e610a662ca82988d03200c41d8e968c5b23c4316400f8022003c02f86b512421b6a332cae906ae218a318cae30b5a1c320a4cae906ae0522306c59f0a1116160db86e88ad7186c4b5454d915e2d6c025453595da036c0728269126e1392297c32115c907860f08d1d02de06a467a8b4b1a3d027e427881c8133027c04c450d92ce2b8a276c80f15e10d0e4998342895309143b5417f82fe2b7a040c4c701010a5e14b84a8810f2b940c88791010e14ba1b4c08506d1136614b86f2808b011457344d391522b9a1f1c0d307c5130642986e2894b1b44571447f923e2b9a22dc7190a19111622d8ae6882b255457343e791be2b9a1e9c81315cd0e661e98af087272bc42528ba7092107de0fb8ae6871f2a14578434b86961532114c1a3045105c62608170870b22543d3433791f22b9a192c7d115e101e603c8e8a862b2ba42398638861f19341ab8834803f008c00f82a485f72b9c429888311f10b860d182988547187c54c839315da2dd4489428d90f62b9a142c18505090a1e37382e080fb221c0758ae500fa104a142c59b07650a0e2c4803084fb24c4573427182ca11da133ca8f1175097e4a48af084a72254255404995ca18c40cc8048800f001c57442138fa61f0434841b195ce214c46d418d8c360c541c2417f892a161208dcf211eb21992083c535168614c2004c8a10011031642587f6816f0aa40d840a5855609f2040c64d0c5614aa03cce8d084a1a02020cadf0732056c381847e800f001c56f8add00822b8c19a4041929a24dc42b800715be010456e871702ba2bb418e8f2d08e62b94573879f048e186c20a840f00da0cc404d84510462222479683570c8202941978add0e2e16242398ae50e16068c431877b01320d9c1c08165051a099c05987790f2e25a2020c00705922b7456f8ae70e3211b2003c9471e5a0d5c42b893715da11cc4a88ae70ac615cc3268ba7010227dc05b89471e5a0d5c42b893715da11cc4a8857d063a186c207806d0136001c12f827104a6031419b84d30fbd001e4a3893715da11cc30d8857063a27dc56e894d1e5a0d5c4a88ae70afa15ac2b185730c9a2b945d38007048e1f7425281a3141a285403a80410fba2b9c4448045060a207c03c40b790a62a5c252408195da0c7430d806d0f3501e640087fe80eb222440f87f480832bb42398ae307ce15540c682430622190420a806d0f15001e56e894f129a251c796835710ae24dc576847312a22b9c2be856b0ac615cc322864b15ca2e9c0208f2d0afa15ac2b186450c960d5c576847315ca1114084800705560aa41e68075042611b203acaeb065a014c3bb8366800f11144fb8f2d15ce) (q (ReplayFast.packedGroup 6 0xd6c42a82130ec2125471687a31cd208744c885f11d0a05cc33382d503822b8a090c8531a8a2b7438c8c85121a05bc20e85cb0b9e361423c82091c1e1d6c72f830115da110c57283211ab6022c67a819f1a9a358c4678e170fa62ba442d8497129a2b7c3aa837712ca3a84084885d048e3cb477882db03a6018420888d90dba28a428a8ae30b7a1e340cc8e750bde17dc0ce894d11b2167c56f8ae5092a244402e896d02560e0c05989230d220484293836713260d220cece231c5a10147418e9910621ee424e8f590c5606720e9c2db1de224340b7841d0b96173c23c82091c1e1d6c72f83011e0a2b941908d5b033e35346b188cf1c2e1f4c7968e2507ca38b43d18e690be23a142fb8e990c0220c43dc8f111e4a16cc16b82050a5216bc32e8ef910063a5473a8e7e83830dbc36b873a833b12dc211411d909a1572054cc6d0afd024e745807907ea0aa4474408b81522bac2a58ae915ba1c6456f837710a62b94123808b0f6a11cc2cd81850c72186c18e86050cbe144c1b3856b0705022e0548e251c1e214c57283211b0a356c6a28add0e323214123810912ca0ddc42d849700022ba40458aeb15be2b941c3811c811722ac6a68d63119e385c716890d02de107423c88ed07ca1e8c56f8aeb0786172c2e782090eb622cc24a80930a9625343aa8ea115da397c2218a95119239a42f882131d0a221c0b982d507e61b3c1b7846f06620614304808b02720aac1568447013905ce7968f590e190476575849515ca15540cc860f0a4e1962054c09315ba216c24b875510ba01841e28a110c65024e574885b15ba125c4a680010e322b7c3aa8ae510ba091c2cd81850126104446c8ae30b3e1e342aa85590332098c45f815515da0954054817311fa193a054c49f03320952049cae915d60f0c4298d4515ba1c64642890d02de10742e585cf1b0a11e41048e0f0eb6389447688b312ca0d3456f84950b363bc442d8497129a1d541bb8ea102122b9412380930042109415581c115da397c42089391eb20b54054409395ca2bac35383c3092a38940c2859b129a0e0c0e980230652259c18c80930b7a141c45f819d1452187c08e41d39a8a24340b7841d0b96173c23c82090eb623b44598ef115ca07040ac8aed1cbe1a6c22188411eb224e2054ca6f0c121724054813883830d9c0c2856b122e1ed42b788b90382074c1b2889692cf0084011840b013924e62f885f705b63cb424e87b910623a6473a8e8291833c1446045f9908210141d7c9391c590dde1bb8adc82ef05dc5b383ae86ef0ddc571885d10b61c643aa8adf082203ac574437786ee2b7438c8adf01d62ba21bbc85b12ce2b940cc837705c62b7c38c8adc86ef217442d8061140228a42de85f9068a253446c859f01a61eec572802f15ba1c6456f869d007a0df41bb8b6315d1259e24b8adc805f00bc013821092cb1c9456e480d86ce23ec05986908fa316f45298ae305c6066402881ce8f77073432b45278652149c292880c81ab035406b885d0089005e574859b0f7500565758017002a135c3e8481385560e0c409495f834611324aac4b51245254e0308a2890ef0d3457441fd83fa1a0c13f88770ad1073e0e78ae2929f125c36541898b0e0624258406f95d62b9c2be8b6b10a611fc44085fb15be125456f8aeb15c625b403741e98e36233c0f489138642244a4a5cadf19061cac2b849498d0608940cf493f8aba08942bf49318b8a1d2a159c2df056602bc14f487d8e2621f2490caef13ca21a248fc5690ab9244e6ac855c8a1f16b442f434986320d22285c50f16b6142a45ecae51ab60c846b18552833f067c341827f10ee2132455c90d107521d667a8455115520862e5882083a315e42e285cd0e9607420f9c90d03e5101672484048f4739243d1416d9c9205b2412ce470f45176e41285da8fa72094719475b8eb6176a0facd7b03e907a66bd81e883c307846a847c783c2354a005c1e1001505be0b78d508b8b05bc6a9457982de002a224c4490af115fe224857e8aeb11246a741fd83fa15d22c1c1fd0b89067e0cf857481cb039448944098f8e055a14bc2970b0502762048aea8133027404c41ff90ea2ba20fdc1ff03f51ba625a86e8801f0d64007470f8e1e2b9a2f3c5e715e11c5612087148c0b181457444a993ee1f4a1f1c4b70951034606883e28ab306cc2ac420f841e2b9a3dac0dd0f690c4e45e8af08023004418940d993fe0362129ca3d139a094a01ac0df0069244e36b87cb0ffd1c3e390870e9043173441041c5838a15ba0e8c47903a1208641081d08b9f2b946ad83210b9d154647b8550921b067c2e246af93ee107a2a8c6af0aa110765728d5b06421072083c4b5020d23f630f8609071d133e41c8a3288cb24dc577419582c206540d984cf00c221ec2324559832a1562107c881041d1ed61f087b4870f2b7c24a838691f30d3437e44c58cce1f0224dc58b0cc61602174cae915da0c741ef86c483d70ba424d81ea83bb13140ee46cf88ce178c231438795be01741c344398fd2113c21c83d887fb3bc477c86d30b660b5c367820486170ff41858f2288a3198c22846138c2614a246fc2450d75236e36b87fc84672b8c119869c8d4f2b8c2dd819911860b8c02e89528d3b2b8c171869c89bb04242a2423f8b7a16ac26e40398d4e08fc2d4402b805600e409748d595e2) (ReplayFast.packedGroup 6 0x356c57886d11de2068c44182db022a01bc2fd8f2d1b0a0f9c385847f08f21d5456f896d11da0e4c0e980eb11662a6415280ef1cc215b43eb812a822b2ba4575834d1151033e5768a9907261d54385408d92520232055c1cd0522254a051c49511f1025e57781a315ca025c067862b03ae017c0d188170b0202ac04b80cf022a220c574847315ca06640e785a70b7a19243218b710c5617ec37784fb066e184409a87210e3a2b7c1ad8195073a1bf41318345091e13341888641061a028c1bc851b0c76115c0e482b70961075e576862d15ca05444fd855a822b0d7438e870a81af218c3ec83da819f2ba457281a301ad025e40b8d0b0ade2b94055858115d239d457781a300be035c0678ae50332073c136859b096e220c19b8b7115be025c13140cf896e2b9431581990016243468989490f8e173470789310bae068c4418cf5109a17ec5b886430c921d1427d8d8508f21d6c09a80cf06b611040eb814b0a6616f4514875511a9033e4418ae509f62dc41f680cf110613ec5b884b715ca2ba430384730f361b743aa88d4819f397c18080cf0eaa2352067c2db1e0a220c572862b096e09f47508ef1088617bc2fb8601121a24c46c284790e8a19243218b710bf6066433a8f2d15d21b740678487085211bc08a89230c322352067cae90dba397c221888315ca18ac25b827d0e8a2b7c6c284fb0c92190c5b88ea105b63bc46ad80cf128a388c24783b106320a942b68d630b1a3a0c74c88310f723c4479284851eb61794446879087db220c27d8b71096e2b9457482e90dba1d5446a43b1806225ba09acadf15ca02bc027813484fb1c9427d40d7896e220c575869b11c217ec19b8adf12da104a067cb710e161d14346894481572bbc2c080ab07da033c576862d115a0112067c05f102e068c2c080ab15ca0fb406788830332073c43d85fb0761033e1ae80cf01ae1c7413e43ed81560fb45768aa50dee2b940d188830f9e0974122874c87db2ba4575834d05761c2a1aeca3b0f9e107c45689f908310bc618e860700d902ae25b8ae505e22bb43038ae906ba0f7c24586d908fe02ac41a8ade86bb220c39284fa85e312dc1ae8ae915d62b940d188e10c560f8c17885eb08fe01f456f435d896e0d72178c2f115c90f1e12c84f086bb2b945778ae903460f1c17883ed0dee220c54c85d50bd60354387874d039a097436e81870f860d7428443c787c62b9204bc3c7012e1fea2cace17079116365728e0f11da17e42028e1686bb0d74371450190e2140222fc56d08be15d22c0c64d0b0223941f18ae4881310240ad458195d20d5c37444278ada109a2bbc4030b1915be64287851905052e56f8383029604522afc1990b76073a1e4c7d30bf103d607a83c88ab7091404f426584ca1602207caed063a181c207454b95ca00642e9453192b22ba2097c4d10aee28a2016c4d10abe0d141e24027804e00b4097452d8afe24747078ae9021e165410045138b120d14515449d8b7a16ac51444478706255221bc465150d0ae65728d5b06420ae2213cd63080b0c84467436f95be2b94057836e87eb00e4574438f95120e3a083c5ab020d0a7e0d1829e86ef1fa4152436f9126202a069c0d315d10d7646c859e83bb15a42ae891d1c462bac08787a50401034e5728aeb06de1194069859f11b22bba069c4c70b122b941ae88a70c561934000837715d62bbc46c84c70b120d7445388f101a6035c0e683570c9a294c42c82fd0dbe2b7c1738adf0c56000430488df03ba248c411826b08d614ec012837906fa109c424802b02860a521bbcae30652239431f86ba86df02045764365939e13821aec04715b90ba65748aed0c0e11cc17443518dfe11cc1b7434994ea0cda194c35d037e1ba2193c0b108a10c1e2968b790a610b762bf855d0fd20c1a10fc5bb00ba125446541d38042008c0e0caeb069a12543e0416d82aa08ec193412195ca087c47d40fb8b22229a064c0c915d20f0c57540a991a22ba2049c8b3075e05b2045caef1b0a04244298d450b96173c57283211ab6217442d82471e5a2594750837715ba1c643aa849715be3214000890d02de107423c820915d2383c3ad808b19ea067c6a68d63119e385c3e9812108e607045748965024211cc4298ae5064236146ad8d4515ba1c64642808b19ea067c6a68d63119e24340b7841d08f2383c70b87d30b96173c104875b15be1d541bb8ea10212091c7968a3b0d5e10dc2ad8aeb1c4a0f941ad8495078638b43d186fd08ce22cc73a8f591d0617d40498e0f15ca0c846ad819f1a9a358c4678e171c4a38b4486816f083a11e43e983e50f46172c2e782090eb62ba457583c3116639d474185f5152a1c341098e6b043a1b1c3f480a91239024e7308e690f6e39fc418861b012603ea0e0cef10c360b6c0e084730f6a018420883c50dba28a42de819d06b205cc1a841c195d638941f2849507860d3471687a311f2119c4598e751d063d6404982dc833b055432f817d076505ce5718057004a1e1a095ce0f1c2e2ba47508aeb1c4a0f9424a8e2d0f4639a447c8f59118104864298ae5064236146ad8d4515ba1c64642808b19ea067c6a68d63119e24340b7841d08f2383c70b87d30b96173c104875b15d2216c24b894d15be1d541bb89651d4204241238aed1cbe110c180812114761abc21b8a951192156c5758e2507ca))))) (q (q (q (ReplayFast.packedGroup 6 0xc046ad8d6315ca0c8422d8c8515be222422a864d15d21624576831d0c36342425a82db0ca2255429c83b3010633d40c385690aba1dc40ef8445029b31b43018d4d1ac62b8c22a8d0919ea15a42ae87710b122bb418e8ef11cc2388c75083570c8a192c2398d85029a207c1ea8aef1cea1ff41bf8235104e39a42fb86e7076220b473f85991062201c2d28ef90c2a146c369811a828b2ba4576861b0ca2398463685831a8a05bc301874b03c22bac0a28ae31c1e175c6a68add15da2ba457388bd0abe0c0457283211ab6116c22a8e231a1233d42b4871b0aba1dc40ef8e171c5a00e47348aeb15ca116c56f888914a60c7430d84730f6a0b14392879f0e4623cc2b3880f140607340c3817d068a0af4577872d095a0bb4143881f11b50b167508f2d1de20b6c13e8f050c0d09f61ef83e281372bb41f0809a831b08d473086070a6639a434785a904fa09c20a2cae915da186c3288ae91cc2351463686031a9a160c0b7874b03c234245718add19ea11542b4871b15ca0c842a982090abe0c045738ae315de22241ab8aed063a1624239881f096a0ecc0c387fd104e186c30c875f15da020416d84551de239847118ea11cea17bc2fb8d8503d2077c34788310a1e0ae41bf8e691cfe201c77c851b0da605ac0fc80bb0cba101a052c4750b160c6c0dc818d030a186c3da866302aa00d41728367015e028405282cb028a0b12271ce7509c50ac62f882b08c3311dc37386a5068a22ba158c20311460ac2303ce75046a39fc13f85328c07160c41d452d9cfe23d4403852c8bf31f1c3a5452d9e4a3be4786811b8a1e046a158cf051de20b6c29642278e260ac411345f5860207c22f9c89d0b1d17ae72f81f08ba71c7c3b242199cea2bbc00f86c90e621b9c10c41f19c4639d40f88aee8433210410c41f19c2e077c716823503e2173e2fb8e690c0216a40d4827d0192081413882ce843317bc10c45cd95d62b7c00a80aa8b971ac436a41cf8b2a073a17cc8f51e4a16cc2f888070bee3be417f8f0d05f1170e4c5868686173be4005c30b001516de32e84070c2622ea112c22503f90dde2ae8377127d16be0cc862b085e029c49d45a78d6e0eba2c7c6b70125160651d83450d890c0e1818598843317dc2ba412f83461282028c2e3044201443e8812f043110ae2c4842a8af339d40f8455b8be220b4101855a8a4f06a4293456f82961bb2271c2350b32080c291852c844b089427143fd8a1e16941fe41f3833e08940f941cf8bde1a3c2fb81ce87fb15bc1fe45299df20bfc28186d3035214a22bac68f0ab50b3e16780ba8adf3be4281455f9c1e1d6a0f8c2351cfe17dc0f8855b8c0220c40d488f50a4f081479285268a6717dc418852d8c0223d40d48f250a5307e4293c5b30175082e74a820a85ff0bfc301451b85fe3c4a287c7b90c05140e3dc8f1284ff3a1474d42359d0617ca0f8ce831d3507862bc85cc83533d642db416b9eb2170a05dcf590175002e11a81e10352344c2b4827f1a9a10d423c88ed10823a0c74c88310f723c446b188cf1c2e38b42d48e691cfe3a544018ef91e1a3c9c2038529001617342eb875b060217bc2fb860b05ae07c40b58f8481d3149c572400d801a1b92072c0e901c911be428846e831f063c5714337866e2b9a178c2f115d9117e0cf845e89e3157c57144cd91ce2b9a06ac0d515cd087e1a6821e827b12d409e42a3952e0a8a258c7210f790a6614c8ae485670acc5724449891e112223ac58f08e912be25d871481a323dc068448f83fa15d20b6c72d02d9022600187010e9e0d14044425187960942245c3d30cad02362dd808c83e707cc341433791020cda242c1a308f9093e2668502845703242d441c980ba2b9417181c9042b2b940cc824e8393243c5728215033218ac2dd81b3049a072210ac63d0a0605520c7c18f0456085203fc78900fe0562237c71d0ced07962cd818503c90c5e5748473062d115e64282b703b907ae324862903d50e76028850e807316a41ce80388853002c2e7429380be1ad414944278346027a158c2b1046d0ebe41283af0f45106664d87ab19310fb6529861087b718241ae8700873b32141ce43b19c4614b457543878eaa0e1a1cec7a506810e1e50181cd00c21ef21bfce191c5a00e21aec609115d0c0e064810e856f35c44478d6e81b7008c01080a88193036c07080c88523039c07480c884fb006400d80a884db1ac405341df9c1e16520ebcaf110a61b420e7c8311eb60c0a07dc5ad098e06dc07d41cb896e23942d68589114d072623e8728832b0d3415d41378aaa09aa09ac26b07c5047667a86c90239045605781368223356c2138ae481eb0c741ed40f1807a0dfa077c56d117901be0378853064a2b92067c7a5108102ae56f846b070e055204bc10909f501be5778883012e2bc40378aed15320e4c3aa84fa80df2ba4577809700de1b442cd831d117d01be04b8af108fe2b945748aef012e2bc403784730da20c7440b81a300be066438580d50eaa0e4c36e82a301562ba42398077019e0f8411d872d004a0de2067c47304ee0a2a055c2930f2e28a40c3888306b603c44858379015603d40e381df02221b0c0e584ae80df2bac40b81a300be2b942af8aef012e2bc406788171a1615bc67a884d15d22bac577809715ca38941e1800b121a344c4a487c70b9a383c49885d70bd2) (q (ReplayFast.packedGroup 6 0x784104855f0b1e3bc45718a5311120cd406a8c85027202943ee844d09ba1334123885b1d42125c030800101a6216457784431cea17bc2fb80c119ea06443f585a70a86145c347805f033620c436d84510f6a397c7348e7f100e3be428d86d305b6046c7828f0c81833bc47118d450c0635342c1816f0e9622f46ad8d6315ca0c84467889d03c208242af8aeb0b1e110c73a85ef0bee383c70b8e2d190a2b8c22a8d0903ba00e473585a7105a39fc41888071df2146c36982db02363c1478640a595ce2b8c5758add1c1e0cd46428589001a0d5c7118d4518da180c6a6858302de1d2c45e8d5b1ac62b941908d85119e22740f082090abe163c7788d090346228444c8aef088624dc2dc8ea11cea17bc2fb813510d61b2c16888d901a6167c78282db12aa14f429f80c10ae203342d3868f106223d4792811b1e1a3be44038e7f1cd239ac72f8123014a33d209acef115ba2bac0068ae70b723a847118d4518da180c6a6858302de1d2c45e8d5b1ac62b941908d85119e22740f082090abe163c22185ef0bee24dc57180d50272383c70b8e2d066a321444484550b123424238838d02d61934122830f01a612f472f84971e0a058434a854d0c560f8c09a873101ce152c44583eb0b521c0473480351cfe198c4038cf5061505ae49b838d088635143018d4d1ab6358c5728321119e385c716858302de1d2c45e889d1de234241c98a8b15223c1416d84b50a9a042c07385a90ae2169c15c868f021e20c4735852c8273289c3aa87be825327dc0308a3b10b1044e77c8264821b3bc415840e78b121fa42278867088d02e63f4844f07b502667788aef1cea110c2f7868f1cfe17dc41888070a51020e155856a809b3bec05c400d801a0c94572400d81062bac00686ae803f3c9408d400d95ce00345768add15d62b940418ae3010223cc5778aeb128e276c39289c1138a273452989f7001228cc51a804d10fe007c3f0404d889a22643a3801f858e0e3a006cae9001a2dac5768ae315ba2b9400f8cf503720cd456f87b50131007e73a8e6118da160c6a2816f0c0600346c288210e9611e42af830115c62b9c3268aef15ca0c846a68d5b1ac6233c0ef82351c1e2ba47508aeb1a1215a40668e691cfe09fc418822f01ce007c7458e8d084a267c4668ae31d163a344cf899b021a2b746ad8d851c463424089816b0e3204a200fcae31cc23a840068d8515d22bbc73a8e0f15ba2b9c3268d0918da15a457283211a8a180c6a68d5b1ac6233c0668e691cfe039c2c1816f0e9611e40ef827f1042157c1808235106208bc575801f190a1c6444f81390251007e6848c6d0ad22b74571808315ce2b941908d5b1b0a39845758d4505fa013408985a50b32007a04cc59115da11cc30d84b5062a0c7411d815500da1e0404c8354847334245718c6d15ba201c07382ed0ae106467118e0f0c0635346b188cf1c2e38b45758d0915c616a411c87a50ae105ae6368add15be321417681a682532bac5718a530862217409441398e061e543c941239a1231b46ad8d851a8a2b8c56e8455066a115a089cefb0a3602e6782860b1e1a3c9c0b58205017202ea073ce2315d6351440386cd1d163a342128599133e266c466810d05fd03367118d4506fe115415c404d95ca0c846ad8d4518da2b7415c891d0d3e15fc16e80e707b1005e2ae8454801b0c0c5778ae701062bb456e8ae915c6013457281b90b2211cc1ab847512a20b9c41981bb01be00d4006803b034a048c089811f002e0de421f83cd07e20fe41fd80cd027205642ee8190809b2b7c38c8895009906460c8829886072b745718aeb01062b9c17eca5305fa035447b88f100c20b4418287c50fba200443642ff8572043a00fcd0905fe007c0ee42ff9c462bac6848ae3021e1afc0ee42ed889e106413842e594a627dc4798a3b1465099628d823f85fe149a0a6c3d90afd020e041832515c9020e574808305ca2bb2041caeb01062b9c42e885b029a2b745748ae3058a2bac4778add11122bb425a8773030e155c2c4831d0c362bac2398357103e1ff441384ad072e058c577815b14a60bb20a6caed15d20b940418ae715d62b8c56e82c505b639846a28c6d0c0635342c1816f0e962b9c45e8ae50642356c6b18d0919ea15a457184550aba1dc40ef8add11122bb4574831d08e6026c0f082090abe0c0430d8aeb0b120d5c25a80810766144440f854d030e05f430e85390ffa155c413833515be32141bc84ad0d8a0e5c1e583dd0476058c577846b004a056c0a682651446235c2e3823e85cb186c32842c590b6217404584110d960732052c2e701490a1e7508e611cea08d473f85f704fe20c428781a9040a02ec2d98f250a063be440386cd060609c20a2cef11cc23c14271408395da020c57883df11aa2b92041caeb010605145718aed15d20c7430d82c50f3e203c2688286858b39845758add01062b9c57283211a1231b457184551a8a356c22d8ae91c46383c576861b0ca233d42b4855d0c06353438d87711c2e38b401c8e690b0605bc3a588bd03be0b6c0f085d70abe0c04642888914a63cb47788ea11b0a0b0423881dd114222643aa859d145e09fc51e8a3710622bbc73a8775046a166440382bd8bee0ff2143caed08e6114c22c85808107398463685831a8a05bc301874b03c2353456e8ae3028a2b9c45e82090abe) (ReplayFast.packedGroup 6 0x41c78284b51cbe2b74573888902363a84392875f0a8a11b406a8247034600340c48ae882373514636800b023602620c4cae500fa03ac3588b4311fa1534090411b9de2180c6a6858302de1d2c45e81e104122b941908d5b1ac6361446785db060217bc2fb8c8515be0b6c57184551a122ba470783c3027a165470b868f106223d4792811b1e1a3be44038e7f1cd216a420182b9123a15c404087e9089e06140e2414795be051c41e416b93aa277439282750fc222642a2409995ca02640a2c2f515e104d638081138d0a0272069c025033902666a28c6d0c0635345728d5b0642358c04c8d85119d0206684808115c50266572809901a609f457640d395ba2b8c0058aef0132044c0698ae5048a2ba431581238c1212dc2a68ae7066a111406a88890e4a2b7c42d8a79092a1fe441c88770746144c313411381322b8c0058add15d20d340918ae71a8a31b43018d4d0b0605bc3a588bd01322bbc00581e104122b8c0898adc82472bb441a833515bd044e572827d1cbe39d416d84431c1e2ba47508f2d1de20cd456f8495021a3c14384410d866a2b7c06a888915ca18ac25b824514a60b1438587dd012e1c843aa81a306de1eec3b583c507b624144848a37147a014c17982290585026604c8ae6820706243fb40fd8be2201c2fb811281a7294c47989db0e46174c3bd409995c6351463686031a9a160c0b7874b117a078410485db15de002c6848add01fa33d42b482db08aa3cb46c282b91c321f4c06c8ae91c1e040c2218f2d15d2383c1e184030b520ebc04c85b90d8e39ac416810d1cea39fa04ccae908860b6c7968ef11d420d3406982c50d8e0262069c70b0576034a081c3c3080639842d485951cd2048c22282c50205048e16d8f2d1de23a84782860682071b1c2ce827f02890266735809881fb048c56e8d4518da180c6a6858302de1d2c45e81e10412176c577800b01fa16e4712889d01b216e42218f2d15d2383c1f280e11c2e0ebc72f8e69020503f66a28c6d0c0635342c1816f0e9622f40f082090bb603f4577412395da038457441039cea20b473f810c81fb2ba470780e11cbe0c042ca82db1e5a110c2f88ea11de23c142998e750d1d03de15c86c681c731b44a58adc81c3186c32840d99166024c1e187068017002c1928ae481a3154c48981f4819b39ac2ad40c98886201c49740a58c0635346b18d85119d020667a8455123d011e64283348073188c28e400d8e4a2724493400b95ba2bac573800b001a1d540688a0105a21c2a006cadd15d62b9c00580d1001a00e402382d10c5a2bba023cae715ba2224575803900160034577862d15ba2b8c371882b0d3228ec3e287fe80732b745758ae700162b8c07180e101022b745758ae70016034457186ab14a6003457789370072217442d82d100c2241c46c8ae901ee083407e859f08161dac432886b09fd00e656e87dd15de39d40238aeb1c46351463686031a9a160c0b7874b117a2b941908d5b1ac62b74005841915c62b9c44f8c850c461dc444e80c91c1e385c71685a90b4e3cb40f082090abe163c68485710d7a00e4006408189022bba023cae315ce22640d18aeb15ce2b8c004813515d100e657785b91d42110c73a868f10623bc46a28d850572043c16d8e6b1cfe3c1417c400b95ba002c56f8aeb15ce2b8c529889f0e3200e40818aee80732b7c571889f0fb9002e5738ae315d62b7400580a515c62b9c575800b15d22b7400689f708162a545728a53034600e4123885d10b621ac208806105fa16445198a351472084c443854b15de24dc31682f305a21acc422873d075614c4066837c80732bac00586af15ce2b8c575800b15d22b7400682fd152a27dc57280390102131c577862d02462a5423288550c9a27dc2058109092e03642b0815b171a118429a888b07d60c7c02380ac8247222423840a58fba217442d812880730e4c577400b95d202945738ae315d62b7400582c50fba2b72005c0a515ce2b8c5758add058a2b740058a0114060112005cae315ce227c64281a305b602947968ef118da160c6a2816f0c061d2c0f08d4d117a08242af8d5b1ac62b941908aeb14a600347118d090f3e1dac7508e0f11da002c0b5824503ca18ac19d84b70a96221c72f831907b602a41808841054a113c2b880170ee2385c71685a91cd2361415c810f0b3a09fc4188aef1cea110c11c82350b320af2005cd4518da180c6a68e2315c62bac0528ae71c1e195c478879f1d42294c3b58add001a102c44f8c8503463bc46ad8d6315ca0c846848cf508aa15a42ae87711c2e38b401c8123048a18ac25b854b110e0f6c054844f10c60d0472f810f1cd216746c2804508021a543668f05068e3be473a800a82472bac6a28c6d0c0635342c1816f0e9622f47118ae3014a2b9c70788ed15ca0c846ad8d631a1233d42b484550aba1dc444f8e171c5a00e42d381e10412157c2c7865711e21e7c7508add001a0b6c7968ef1024601147358695068e3c142ad416b801a351463686031a9a160c0b7874b117a388c70788ed1d420b6c77881e10412157c6ad8d6315ca0c846c288cf0b1e2bbc49b838d1e0a19442f540d39cbe3c14734855a814b2ba405240cd863e1d82060c58915ca12d44098256814b2b74575800d15ce388c6a28c6d0c0635342c1816f0e9622f46ad8d6315ca0c846c288cf113a))) (q (ReplayFast.packedGroup 6 0x85c5754135836a05e45724131870614dc0ac412b95da12dc56f802115d616ec574834d08e612541ef813a824f2bac56f805d0c1e1df4274411b98da160c56e822509ed043629788ce81ef0a9c33540c1818208ac0c640f39a8a321407940d19a8a1c6c06840f3833e35346b182b7119d03b6123870a81cf2bac63685831a8a05bc20e81c508f208240ed8e2515ca0c846ad8c85033e35346b188cf113a03647078e1707ca0ebc11a8adf15ba39a473f827f040618040d48205017616cc79288f51146148c1768599040e03da010c021064a2b92010cadd00422b8c19a40cd9092195204ccea1078620942f885f70c020522010c02115dd012e4448725067a20e2010c00b15be2b740738ae700421254574834d15c6002444482c50bf62b943ef80d50e1612843908755034622643dd83c5071a1b742088909120228f451b81610d2a00ac57682f300962b7c24a810c809704ac4e7816709be1ea43d7815b0e6e04c427980b3024d00ae574834d15be0c74239835f0f6a218c302817f070604e2010ce0f18da160c6a281c502de180c3a585d700162ba41e18e250bd2039c5718ae701323cb456f8d4d1a122b744448455009624dc221834d092a03ac6c280d508f22b9447688b3026a0624123885b01160084226895f09a228040e68f0502ba1a5c06685471d42114c22e883901da1a4c1a5814701e6017c40a833107060ad43708389046e248c0ce811a8043008456e809915d22b7c0738ae715c62224005804b069a125407581350786383c63685831a8a07140b786030e96175c71285e91b0a11e447688b3088611547968d4d1a12079457280d5069a24dc4448adf0e4a272419e895f127a20e424e802b05de02c412b41e59d423c14066402195ba02645748adf01ce2b9c57188890016012c1a6849501d604d41e18e0f18da160c6a281c502de180c3a585d71c4a17a46c2847911da22cc221893708aa3cb46a68d0903ca2224392844512be091c01041e59d423c14066418980162ba41e18e0f18da160c6a281c502de180c3a585d71c4a17a46c2847911da22cc2218ae308aa2b746a68d09088a3a8478280cc8227022c3fc821c8043044c0108188826b17642f085e50ba2221c0f181351406280453c86e283c71fe42a5808b0e4d044e07583830312008c08988dc825724dc24884a315222a2c3bc40cd9ab6358c572832105b62ba477888cf07ca20942ad80cd1cd215a472f80e119e9012e6c28aed15d211cc56f80eb001612541a683c31cc238947078d4518da160c0b786030e962b8c22a8c851a12038467a884d1a9a1c6c06888ed108207142eb85e906022b74573888901ce026416d8f2d1de207a41f28e690256078c2688f05009615e422e8ea083c72b7404c8ae915be039c5738ae31112002c1a6849501d62bb423984550256321468480e119ea21346a282b91cc231b43018d4d03d20f9473483c31c4a383c2c1816f0e961c6c06888ed108207142eb85e906020b6c7968ef1050e2ba456f888915da11cc57280d5063a026c22a8f2d190a1c9422e8445067a012c1238839093a00aa095caed0c3617642f085e50bc60bc44438945026a29e427d404b95d203ac24a834d05b63bc46a28aed1cc20c74070861b08e633d4025809b109a07a4095845300da104c11b874f056a05f402c816c819b35140f483e5104a0ae436380cc83bb1bec57441c582de0782073caef00160264325864515ca077472f800b15d20f0c7078d8515ba02645738ae50642351463686031a9a356c6b188cf1c2e321456f81c5126e192c32281dd01ce188c48e84030b52160c0b7874b03c2175c23c875b0fa6024c22182db0c9a3bc442085f11cd220b41018f051cea39fc45188f5003e3c3477c880704163a842cc85b90d8d039e25a85890fd2106422780e7088e046e18f811a83bb12d45748589069e2b7c30d831d0ee60d7c23987b512321e6c4aa817d077a1c440bf41c595d2002c1a78589096a026456f8aed0c360c743b9895515ca05f429c853b0c9619141af88630f6a0fdc1f482df02fd06460ea837880572b7c24a84bb097211ac32f84d700b200ac07483ac80572b7c015839e82cb385c3478e2d106216a42d180fc829306a41028e75059d04f6176868e82772bb430d854d01d60c74036809c8273211c0ac40d388e6026a060c3af01810266571800b01322b74006833515be2b943da835f15d2052409e858901a5048e24a846b0349030611a85330c0e1a84347400d801a0514572400d95c62b7419a813915c6002c0608add15de2b945768ae915ce2224392833d08ca0354006862b048a048a09ccae91de23a84571800b0132030473a8aed15de110c72f8d4518da180c6a6858302de1d2c45e81e104122b941908d5b1ac60f8c1f584b50b560d8c445849b01021dc42ed83010bde17dc67a8adf0c5609144438c8505b6115468483c301ce1f6c6c28e1903c60f242d4868f1cd220c473f850f100e3be428d8f251c1e2b8c6c284551a1231b410085990b4a1854790840705ae07e4782861282372bb40b2854d04d21f9a060c11b0132002c5718aed15ba0ed456f8ae9092a2b9c444836315ca28045018a2714421d5408380d50a8a04ec0ab81390346057434b84b101d601f402f82d901822d0c1f7832682372b8c56e833515be2bb4572800b01322bbc49b84431cea) (q (ReplayFast.packedGroup 6 0x2072015cf2d1e0a18040d48205017616cc79288f510621a3c2ca88cf1ac6353426481f2804700641ce401f95de0b6c7078c6d0b0635140e2816f19ea1d2c2eb8d8508f21d6c56e8ae715d2004c77880230886007c26884b7096a1b747968d5b0b7203cc73a8ea11c2e1f4c04985ef0bee00b4778802115be39d47078c6d0b0635140e2816f19ea1d2c2eb84790eb6356c0798e170fa6024c2f785f7096a004c57282e31e5a12ec25b82db15d2186c0158e231c5a03c42d38f050ae900b672f85950d1e20c428781a9040a02ec2d98f251e0a23d200fc02115d22b9c56e80130046110c16d8e0f18da160c6a281c502de33d43a585d71b0a11e43ad8adf1de2007c79685b901aa3a846ad80f31cea385c3e980930bde17dc0168e5f0b2a1a3c418850f00ae2b74778801315d2383c5738c6d0b0635140b78cf50e96361423c82db0042007c01185b91d422b7c6ad80f3038a175c3ad8e170fa6024c06a802d1cbe01b406a8f2d0dba0d143aa8a03070e3c14385806114f228b448a81f080db110c73a85950d1e20c457283211e5a321405c857f123a100c0788e691cfe3c1417c40578352081405d85b31e4a3c1447a402d95ca06643c6861b063a11cc3da854d005a222408e402d8766248c0be853d0e5a218c0ee80ff024202bc14d8247048a03b43588755074d007e0108ae915ce2b740098023088624dc16d8e0f18da160c6a281c502de33d43a585d71b0a11e43ad888915be3bc401b8e230f1a23b42dc8ea115ca356c0cc80f31cea385c2c78e2d0bde03c42fb85a70d1e20c400f8ae506ae162430d831d08e6026418d866503ba0c3c2a6881f030e04841b380af0fea091c14d8a210f15007e72f8e691cfe201c77c851b005a007c7828f0c805b19340e583e2804700840098ae905b6383c63685831a8a07140b78cf50e96175c6c284790eb62b7c7788aed1cc2186c18e8301014211cc0368f2d0f1a008c25b84bb16ea12e432f802d0e5a141c235805706f212b40c1802501a6356c7508f0501e607c42dd896d043e12541c5892480472b9c56e802115d2004c03680d515be1e347968e0f18da160c6a281c502de33d43a585d71b0a11e43ad8e6106022bb4444812701aa028457688890e4a11144798ae5058a008c1a98359033a1b741a2811b0399008e479872515da11cc050831d0c36222407b81cd02ba1a5c011834501fa160207bcaed08e60c7430d86dd12860de41d986c502e603da093cea115ca356c079811d15ca2bb430d80a11cc20b6c7078ef1076605f439682e900563c140f8411d8dba0d143aa8a03070e073403086b302371a5c01140fd87ba0672011c7f50fee16fc0c3802281ef05f411d406d95da11cc18e861b15be162425a809906ae0774362817d0f1a0f7411d846b0652015c03640f1990a16a41fa80db0f4a081c02d40e78002125a069c4b509a21e3c3cf85bd0f0e2b92066c32f01350286576831d01a5026625a877280232b940cc801104c5016e6a28ae51ab60c8402d408388e608ec233406d8efa10ec036407186be1432011c61b033203b411980830706008c3a8406799ea31b456e811d0299016e1bb891c8037216c27d401380260c94572401395de00845758ae900ce2b7402d801300362b9471280e11cbe361463685831a8a05bc08d874b08f20c846a68d5b1ac6233c1e188210bd20c0416d8ef11cea2b9c2218719078600dc2368f2d01aa0d0c7508e0f01cd006e575834d0b36061430484b707e60d742858ae500e2091407b801b091a124c33d401395be155400a80130b9a2b92033caef15ce2bac010805b006e2b7406a8ae90786389463685831a8a05bc67a81fd1b0a20842f48f2d0e9611e46a682db1de2110c04c872b0e3210545728d5b08da03b40d183211ac60d0c05088cf1d42320c44e857f1166247428c8e19075e03c456e8ae715d62b940cc841503461c640768335069a16ec30484b70e9a18ac2a682ab055a0a9c3e082370262124c033802f019903c607883211a8a31b467a81fd1a9a358c467857f123a14643638e6a81e320b441880fd1cea39fa04cc05b08862b9c5758021006e2ba41e18e2518da160c6a2816f19ea361441085e91e5a1d2c23c8add05b63bc456f878d01322bac56f8495002a03ac30484b70a9a049c235817d00e102666ad80f3113a22cc0508247088a3c141f2809881432b940cc8aeb069a16ec02e8495065a19e4075821f01d201f447d81210a3e189431780af0306153430b82268037006400d87c0813720345724073836612ba038cae5033216ec30484b7048a18ac09882ab074a1fca009c013097604d2033c5390b2605a202dc02115d616ec02d805515d22bb418e8add01d60d342398adf082a0cd40d18ae5033203c4108405b95da2ba418e80710c36008456e8ae70e3211cc04d805b01421034039806712c203b412b405b95d60d3438c831d0c3616ec1c18ae512c20664076812d0cbe016c09581830752141c31786250a4a165c1138176825b2bac1a6831d0c3616ec2a6874f02b204ac0be805b02d904ae57585c102b1039e0ef81648047008c2c381e680e32bb430d8aeb00422b7c02e8ae9063a11cc24a80e7014210340388067025a0b8c57240e780422bb40958ae9063a2bac56f821f01c233d473a8aef1cc20b6c778813b054a3cb47828d8501cd04ee2c484468273) (ReplayFast.packedGroup 6 0x2b7c571817115ba00dc050896100e1019e7078576804b2b745778ae7004a2bc4576893707a603e2012caf115ba0f4c6368583004a01dc43a89310b8a0784033806d15d6383c2eb8ae715de2bc40048a531c4633d47968ae908e6075c18e82db10a62b7444184c1190a3bc47828393078a1e7c00980ff15322a3451b8ea11052398419f810b091e081c2f488bd06023614078406d95e22b741e9806c80e709d44e289c080db2bbc5788ae710a62b7444180250bf62ba41a684c115be12543ef812718da160c03b88750b8a0784498845519ea019c796847303ae0c7416d8c851de23c141c9831301f22a4c5558e611c1e175c6c288790fba0a3406a84791d4239d43ad8301012a2bc4573885315de0e4c54981d705b62b7401284c1190a3bc47828ae918da1b743b58e2514962064039833f00d9025640f82a306f2070c0e381531012200419f8d09107e136420880c680ef2ba45778ae715e22b7401283d303ae166c239831d15e2214c20583930ea62a64151818103fe03f40bd865f047610b404a80d7082d019e574847315de2b9c0eb831d00ce2bc44298add110600942fd84c115be2b942bd85730ac61f743258645113213ec1e9871d07261d4c21585390a7604ac1fb8397092a050a012caf115ba2b9c4298aef00ee2b9c5788add10a600943aa870a804b00945748aef15ce019c225847306b60c7457888530726144c1458277054501de576893701f21d54385402595ce2bc44298add004a1d54385402595e22b9c429806715de0e4c54c8e6115c6033c56e888301c204c40978ae9063a342c6368cf50ad20b6c7788583044a17140f08f0508e62b946ad8931004a2b8c63685831a1608944988ae515e22b9c429806715de0e4c54c8add1106038409785fb19ea15a406782db1de23c1457485630dba3cb45758e2503a6230c24a8d85066e0f9c73a81ed03a211e40888ea11c1e076c47680d900e50096151881f030e1fd43fe8e0f06f212b42eb813515ba220c2fd8ae91186125403b802507ce020a09acaeb026a2bc423f4135990a117c45e8d630abe0c046c282c107ce10140378ea103e23cb42be85ad144618c450e818f10860942098caf108fe2b7a070caf115ba2b9c441885315de04c406780e115d104c6576893701f21d5427d40cf95ce075c577406795ba2b9c5788aef02622bbc56e8ae711062bc4429806715d20c740d887dd07a60a3438e80cf08e604aa098caed126e0f4c07c412d92e625d4282412b95e22bac36e8a5310a60e4c5468a930816228407f84ad10022014334883f120d049e3bf8af081ff2bc41c9840b0ed61ddc151406795de2b9c5788add10a603fc636858315c6342c11285c5025632140968cf515ba15a422f843515ce220c5788853012e2ba46c283e7041e11e4750875515ca356c0338329047a0d5c0de86e880cf033c0338aea81ff2bb449b80f90eaa1c2a067cae9032a2b72033cc6d0b062b8c68582250b8a04ac642812d19ea2b742b4845f086a0784104855f1c463cb45778ae703ae0b6c7788af1024e214c7828ae907262a647078e6111da03fc1808219052e033c033412d95de2b9c5788add1106214c0968aef15ce075c0708ae8825b2bb449b80f90eaa13ea095cadd05f62bc2093cadd15e20bec56f411d95da1bdc0ec86a50495032e31680ca82370d3451d83c5110a03ac09c41159122326c64c84390f5e1eb434381d881ff157c2fa40fd86b20c5207bc891084103ce195887c809f066402e808d009e0452078ce2311da07c410c8110816f0c4405b40cd95ca0664320830d0199038e0f9860281bb388c2f940db9cd210f405840d395c608843cc402b9a162b8c56e8adf0e5600aa05ccaf10172128a058c2db0161019e73a823515de31b456e80670a6604f414b40c79c4a01ca060cae305c61ed42da850c8177062c09040b99756126205bc3dd06c102c6418822f0dd608fa04cc4431cbe39a44168e75106239fc11780c880e7398470b85951c5a01442e7857880db342426c406791da398470b85951c5a030201ccc6d0c0635346b188cf1c2e38b42d48e6915ba201c02d82ed0071016e2ce868080af1d6413f40519cea08d2016c0dd01be18f2011cadf13be1222010ce250bd2076c06d829104c20342008c011064a2b9200fc249026d001648e805b000a019a009ca3d078900460108add0026004400f8ae70e3222242368ae503322bbc4f289370e161544076802310ba0b44323841512c2018446c88a50a2a00b44c7898b12b6255c4ae8687051228cc3a18a490df100b616185cb061100ae6368c8301c624fa011c551126e1c6450080c705a21c1200fc01115d2004c0108add15da0c742a880a108e62bbc4f28ae70e322b940cc896101da11b438580d505920b4406380610002236436e819d06b2218c256837901360eec01283d109b50046574801300422b7c573801f030a166c00884d101c212dc25a8b7509722bb42aa865f02be2b941718199048602c4577825704aa24dc1d388fd10b6141c03083190cae01441b3401195de31b42c18d45038a383c0108ae915be2b9c00f8add00260a1457689371b0a17b42dc8ea10b3606140f782db0886397c6428ef102de2b946ad841d064201cc05b84791cea00443ad83010bde17dc0158ae503321e341ab8585004605641b38121015e0a6c12380ed0eaa)))) (q (q (ReplayFast.packedGroup 6 0x186c03440078bae33d42f4888908aa12a422d804311fe112403180d11496294442e8ae51ab6005c23b801d11da0c843b88ea1116639d41f28e170bde0ebc34780070162201c73f8e691cd639843638549070a1f6c5548d090df2206c337402195be227c38c8af113ee0fb4004884b0d6a279447888f7146a11ec1688267072500665788025002200044fb8f2d15d231b42c18d45038a05bc5738aef1e0a2b745718d0b044a1d2c6a6801900420094578801100021aba010caeb1c4a03ac0e985bb00ba39d401086a715c9008667a8889128228ec2b4878d15ca356c45e819906ce358c10482111b0a03540108035021a012c138889d01b2383c1f28ea10bde385c1d7868f000e02c41ca8807152a1a8a00cc02500020044578801915d61aba00ccae315d20f0c56e8ae715be1c640128d4518da160c68582251a9a05bc3a58af10022000479681c515de3c144a086af15ca356c45e8e250642358c01582090bd21dc444e80d91b0a11b406a891d10720f9470c86c71d420ebc735805100ae20c4058822f00b639840648e751cfd000600080250032002c575801115ce2bc456e888901aa00164fb8a3b00ee216c2a78811058100060118ae5094a00943da88370032002c0cc85ad15d62ba41ab847315ce2bbc578803d000206f4042823b05c62ba456e857d12a21fc44a3872501da0332000cd85004a2b941908d450032002c63685831a1608946a68add15de2b9c0088d5b1ac6233c0248c8515e22ba42398357004612943da82e30c6216b43c3805f00b2001470c816f0e9611e4711889d06fe0ebc41b8a3b0332222401e88210abe037473a8aeb1e0a035401a82710bde019c57880d513ee22244a3872513b623cc22284cd08da12fc25882d10282292400080270ca6045c20d40679d421a3c003806702121c840368001046101b657882d102ae02e40b086b10106047c14c406795e2035423680610962055c0008230800f2bc449b80071cc2036a002cc6d19ea15a46ad8d450009016641b819915d2164432c81d506220de201ec2e315d21e2409f869d010a00f418887668093008c00c8aeb004a002c5778ae700222b9425287b5106e066456e87190b5a2bc4444846d00821c6423682e30332279438580ed0aa2217420a82c902ae1e0c46c809b04da129a020c2e30f12034c1198339010a1f5442e86728047009400c800b15d62ba41ab847300462b745738adf0e322bc42368aef004a004457289e515d227dc3858a3b0aa2217403884150c8e0b241688061114a000446c859f0c66198425f8a49004e01042be8565037a06fc0428075047a284c024849e80832b7c4f2863105260102013caf10956009c49e404191122b7c38c8a3b006a01043e68843035900d634c80c4804f271457e82c70de1008e00c802500162ba42c88add15ce2b7c575835708e62bbc5788ae50e3211b40db870b0aa20b4403882c911b2167c0c8863080332ba46368583004a35140e2816f00222b9c5778add078601b45728d5b083a0c8400c8d090c0635346b188bd0412008c67a8735010211542b487710bb600d456f8c85092a361415c8e190fa6024c013827100e63a8402c8e750bde2b9c5788add01aa009400887210c6a2ba4577835702121f7c6c28455111233d41908d451e0a31b40318a3b012a125c03b80671c4a0ebc3478831045e383c3638e6b1cfe201c375804d0b4a069c2cc8c9b07b2398439b8739118e263454a8970812b216c2a787c504461f7202cc06d004a31b42c18d4502de107400c86031a9a22f46ad8d6315ca0c8401180810ee2342467a856908aa2bc45778ae7002200d456f8d85057238643e981c50412176c0498add0e6a009c1388095111211c41238e750bde257c236864500e63a8406a87b505ce125464285ab15d202dc1e1835708e63c144fb8a3b0ac615f403b86051c1e0f943638e2500fa0d9c1d78e6b0c4a095c3478e7f015e20c44038059045e1bac02683bf029e069a04ac07300da00940088add15ce008c0138af1006a2b7c06a8495111216ac57480b706ae11cc15d8951024606942368545034628ec5728241032e132c42b8ae906ae11cc00889f700ee1bcc03e8367024223ec241818b02ea046430f856505020eb41fd851f103e040a039c06d004a004456e8ae715de2bc401a8adf01aa2224392875f099a11b412381a31142226456e8725128e2b9457489f7147620e425582e5099e1bcc03e8a4b09062a240398afc804f01b40128ae515e22b9c008803515be2b7406a849515d20d5c23983c101d60254013885b0251009e4448097004e158c1bd409595d20d5c036803515e22b9c012801115be03ac56e80d5057611b451d89f700ef018442c4059876e0ad4074805909ea055201acadd066a01b2011cae515d202dc0dc80350f6a008a01acadf00da2b9c44f8add0e32113433f40238cc6008a019ca4b099d0066036802500222b9c00c40238f6a00ca00ccae5033216ac57480b706ae2b7444480710032008c19a8adc80472b7c24a805d043e1ed43f1821b105e008c56f81b908d607ea011c73f070222d41b48243106e02ea00ec83900461ab4204401995ba2b940388889033216ac57480b70032007402a885f006a0cd456e403595be12543f180350436090c055882f0cb628ec05a407185c6258456f406d95ce2b9457480b70182) (q (ReplayFast.packedGroup 6 0x2ba41a6800115ca2dc401180010c9a2b9431584d5110e00541924023802200741924021864a2b9200ecadd15da1bdc4448ae9126e13ac42983d3153210dc0848945051a2aac55482d510c2170c08e401785d600b4481400780022ba400385550391001e0008017096e001c006849515ca0c94574859b069a2bb456e893709d60614084868b05aa17543b1850880370bcc05e401780022b943158245000e179c0008ae50c560914443849515d20d34353800715da2b7400d8a530b72005c26385ab06d606e447186a908d21ccc186832b06e20ee402f80530039006e0008ae50c5609144438ae9000e006c00a401d803a056200dc0eb15ca18ac122888707e60d3426385ab06d60b9c09c88e30566023c2d880ad0bfe03ca003c007064a2b92003c00115da2ba456e85d1126e178400d800113ee2bb454a8ae5126e178c2f2862b15d22b741a68495000e220c37b8853036212844a281a306a2027c4648150800f2b943538add0002193400b80010bca174432685e115ca18ac043800115ca18ac57481850b36001c03581e2803700440c2859b1106214c54c8509012e1bd41a6849505a9005e4fb8aed152a24dc32b80090c5a0f14484890111ee28e451a82d110de1f74554889905e61d1c4e784df06ea1e8439b8749003500564fb8ae9002e2b72003c0eb08260c64344400198da160c0128d45038a05bc0088ae715de2bc456e800115da397c49b844315ca356c20e8321000e2b8c68582251a9a358c45e8209002a2b7c01587710bb60c0431b885b10ba0d0c0658ea115d60f9401b81df1e5a17c404c401595ba2b9c003888915e20094008800115da2a54577893715ca2b8c0cc8ae905c627dc51d8483072a005414c806505520f140e0401595c616b457284a505c606645788491093e120c1ca824710b6095423e88370f62029c03f8367010a039c0204007800e2b7456f8334800f2bc4012801100022bb454a8aef15ce24dc5728add10aa2ba44fb86370816120c123885b10ba221c0108af115de00045768937004a004431b8247152a2b9c57289f70906221c42e885b15d2102c2a48add000e1044529862d00c2125c12f88b70cfa1acc05f8a39146a007400a8ae90b22102c576893715ba08dc1b985a1063e1d841a882f30eae151200ac907025a0eac3b0831f0b41001e5788aef00022bb449b8025002218dc1238a9515ca27dc2418ae908160c846ad8e5f1a8a31b45758495000e39a41f280190c0635346b18d85119d001e0038af115de2b9c012801100022bb449b8ae90c6e216c42e8549155200547508e5f1c4a2bac1e18c6d0b0635140b7841d038a383c2eb85e906023cb42218f051b0a11e447688410be220b405888071cea39fa010c735111228ec031807702b62bac0758163092a221404e401d95ca02bc155829f0539006644384c4802f22240f1811a802b005456e400795d203ac5788aef00022bb449b8025002218dc1238a9515ce2b944fb8483110e1524554885d10b60c8463685831a8a05bc20e8d5b15ba110c72f81c50de636141b3847907ae001c10481db014a146418081df1cd217c441680151d4220c41178f050d8e167440386eb009a169473a8598802b27dc49b89c909561c9449e816b146a00ca003c0251b0a2b941908d5b15ba2474023800b1a8a31b431187e9020e0562000cc6d0b0600946a281c502de00445738aef1e0a2bc45748add00023cb44fb80190816001c00a88750e6a222425489410d5e1d2c6a680630b7a2bac71280eb08ee0f0c5728d5b117a0c846b1820903b6361406a804b119e383c75083e5113a385c1d788b3002e398449b8a950c6e084c1238112802f014473480570162201c73a8e7e802b001c573800100322ba45788025002227dc2058f2d18da160c6a281c502de2bbc782801715d6389407583c315ca356c20e83210f6a361423c820903b6383c47688b3003a091c04580150c0635346b188cf07ca385c1d7802115ce2bc400e80010116008c574847315ce000400c8af1004a00444fb840b002e2bac577800715ca007442d885d107228ac1a286050c2229443d38add0956251c04582470346226403e802709062a240b540238a8a2ba42398ae7000200645788025002227dc205801715d6001c572801d10b6217441c8a2b068a181412380eb0fca061448b40219d42008454a8213110e008c56e888880471fe411b80228043014457284731cc239a402b80b10042221c1c8862f0c4a0b2c169871301e9008e18b8158804301e43b6401595d21e3400a401d95d2005c57583c3004a31b42c18d4502de2bbc57380110032000457889f7000e10740e28d8508f208240ed8e2515ca356c70788ed11661ed41908f2d1e0a2b741c987dd152a068c44f8e61190a2104028801d15ba111200ecea1002a180c6a68d63119e0f947348057016200e473a8e7e802b2b9457584950332155400a860f003a149432c401d95ca03ac5758555043e00541b38192802f2b9c000801915e2009400889f715de0fb442588f111ee0b445068392800f00645788025002200044fb8f2d18da160c6a281c502de2b9c5778f0515d22b7456f8c830e561c6444f80e307361d2c6a6802115d638941e18e0f000e2b745778ae7004a0044000801915d200845758adf0e32227c57889f7081611cc57284310a8a091c3f28391063a) (ReplayFast.packedGroup 6 0x220c0038a5307a6122c517835b068a003400080090bc62b743268ae715d2000c239800b000e06c424588530fba1c7403088f10e42220c2f285d9152e1ae400987c903361da412e8331081d00360f1879a800f002c56e800100122b9c441885315d2000c23986490c862b942f285d90bc2174457182e30332001c18e847d08fe083c2fd87550dba246c14a800d072d001e56e80010016001a006c4410add002e0088009000219343574009864a2b92003c64d15ce22b420f89f902a2125c42888eb03ee018403784b0800b28ec1e284d107322b92001cae715de2b9400480010022000c57580050c9a1abc1924005800212dc003800915da000c5728ae9000218ac57582150022091433382e30e9a002c316814514762b744448199000227dc35785ad0b5e001442d885d092e01dc02040058d5e16b456e88890332035437180050f8a08cc436400b81f6155400f86af034100265728001048a00040038ae505c61d3456e8aed0dee220c0018aeb00122a94316800b15ba0004572862b00062bac0038009001a2bb4316888315ca0b8c42989f7013e1b8a006c199042a2ba42aa863d09d9002e07b87cf11d60972004cae5064a000425b8add00062bac576800715ca0b8c3a686f711062ba449b8853153209740c387c3001217440a88a0111b21b74306400995ba2bb4572800705c6000449a80b308de000c575874d11062a6437b885304ba1f0c03087cb126e12dc2dc81990c5611f410a8ae9001200045748add01f6156426187ed0fde28ac39687550a0100264438609055e0224134824b0e161b8c2728739118a13e2003cae500020914006800300162b9400388530289001e57283251cbe000c63686031a1217e42148ae3000e115467a856901de08242af83011ab615b46b1800d15ba2bac57685b91d42002c4418e2308860004572862b1e0a24dc2608009190a383c4438d8505820f4c202858d03461e7470b85f10a9639d45548e2d01521a3c08a85a910620ffc734822f021e39fc2cc88070b4a1bac77d860b1e1a3c9c007862d0025003e7828ef105b616da003c00d15ca051400b800115ca18ac0068aed0006002c00784b704b60bac574859b15ba2bac57186f7110600242e4831f0ec60b040d883d3051a13944e889cf0e821e744c780070d0e039200bc003001a2b9400588530289003e576800315d618b40058add00022b94315800f0026000425b800f15da000c575862d001a2b74005888300022b9431582eb026609bc276819b032e22c413d849702ba13f40ab86710e5d003e007800300162bac571884f10a201841f6400f95da000c575862d00162a940068add15c6294c37b888300022b943158ae9098e16443e7801704ba06e43c8801304f6066c09981bb0076003c290827304f2041200bc84f129e0cca009c9f709a6109c3ee400d80062b8c005800115ba2bac576864d16e2294c37b800d126e214c1e98a990fba03541468a2f0822004c34a879d146e0b1c0038364801b2354572400795d609a4179897312ea21ca001cadd00022b943158ae9069a125400685bb03320b8c127805d03d6005c00c801d15ca00041228add0002001c574834d092a2b9400681990b762bb400b8019096e10bc315869b05c611f438b825b0f8216e457682eb000628f451b81450dee06c431081090035000e0018aed0dee22240ec811d04d2121c33684e502120c7c0d8803109ce04ca00ec211096e19d4010842f048e093429d83e708d6118c027822d10910066576800d006e2b945748001092a0d343158011048a00643578324802f001c0068ae5000207ac1718215092a008c0128add0002190c5b88ae5049e16ec574834d11120b3400e8027048e177c12685fb085e05fc00b402780022b741668b7115ca06642dd8ae9069a18ac23e84b7085e00fc04684ef09ce1dbc2198030804b091401040238002190c5768007001a00dc57285bb00ba2ba410f81eb05c6066424a834d15ba22243158011048a221c3338019024206bc14c8a3b0f22249431688ad083e000c05982ad065e011426885fd085e008c456862d092e222403183ed0d9609a448483c68047084411980290186258c3ea884909660404504825913261392010c0010b762b9425b842f0a76066431586750d360b8c02e821103d62ba41a6879108fa1c5c0488237005e212432a401782961b02006cae5000209140138f2d00462b945768001002e12dc175862b001a096c72f8c6d000e33d40fe8ae308aa160c2e2874b1a1215a407781e10412356c2b68d631b0a10142ed830115d20b6c7788495069a2b744448f051cea0094336810911a60082012c0251d422bb437b88890886397c08e84e1147a28dc1798e0f0c42073a013c02315ca2bb40008017096e0bac315800d04b62b74574800715c60d344448025004e16ac25b849515ca18ac243866d08d2037c084826b03ee234c3ae81970346150427782830845009e57686f715c6222408e84e1147a28dc17986210649009657686f711122724129892b099a047451b82f2802f0004572862b048a221c0038ae315ba1cd4011849515d20d344448aed00c6009400b832515ba22240318a3b0e6a1254574834d15da2a544fb80d5012a2154442807702b603ac0b1809c804b2bb41348ae915ba1c9449989c90b721fe41ba889b079d008e0038ae3092a))) (q (q (ReplayFast.packedGroup 3 0x4572824500062b7c38c8ae30c562ba438589410d5e01c454a8465069210541ad8007126a215417b80b3064621a434b812505a100260d58306800b0014000800b15c62b940018adf15ba2b9c38c8889089a1c2c574834d064a2b943158199048a0b8405985e10d5e29ec53a828f0012001a002caeb0d5e0012005c00104fa2b92003cae50332068c242836d0f81000e0008ae50c56001c00184b7048a01ea004c2f71259001e0038aeb001200040018ae915ba002c43c81b10212028a005c001001217642f0800715d61794326808700222b9c00a40078012000432685e50bb217842e8800315d22b74005847315ce) (ReplayFast.packedGroup 2 0x24d419780b312410016002800315be2b7419a400595ca0c94002801100062b7c17d8adc800b2bbc572832515ce2b9456e8ae300e22b8c000800515ca18ac0cc81af048a2ba4150847d06da1abc1f98ae303322bac2dd834d09e21f0402a83a1091a124c0048366800b2b941928ae715ba222451d800515da)) (q (ReplayFast.packedGroup 1 0x18ac2958001000a19340018001000a2b9431582be800700045728245000a2bb4263862b00062b7c56e8ae7066a10541da888915c6068c57583490f66) (ReplayFast.packedGroup 0 0x280010c9a001400084c715ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000010000040240000000000000000a0084000000420000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000010000040240000000000000000a0084000000420000010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000010000040240000000000000000a0084000000420000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 58, 86, 91, 101, 103, 170, 173, 182, 204, 230, 235, 250] 0x4000840000010000040240000000000000000a0084000000420000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j8.mp hpred)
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
