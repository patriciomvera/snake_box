import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1696cb29a)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1be1842f81f) (leaf 0x13225444885))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1a626c49883) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a23346588d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x123816))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15229c43827) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1d21e438869) (leaf 0x11c888))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11519b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c698c7)) (.fork (leaf 0x3043084908a10c21041802) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xba15429815) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1857032aa)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1c619431823) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2644b817) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c234466891)) (.fork (leaf 0x10a17b) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762b45582b) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca33462885)) (.fork (leaf 0xe21bc34831) (leaf 0xc6585308))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023c474871)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba1340e80d)) (.fork (leaf 0x10f1b3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 97, 1] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 60 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x152874)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742c851) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1aa2d44c895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a444829) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x20230458841)) (.fork (leaf 0xe21bc3384f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1922a444887) (leaf 0x12b826))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1822c454831) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x2bd)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee19c31847) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b635c69853)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x17a2b45288d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1ea1f43a835) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2a452825) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1151dd)) (.fork (leaf 0x15a2344280d) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x16a2944a835) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1706d95b0)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x10aa13) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846e8d1)) (.fork (leaf 0x16a25449885) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3446684d)) (.fork (leaf 0x1f21e43a869) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23d474879)) (.fork (leaf 0x15229c52829) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023045f8bd)) (.fork (leaf 0xf61ac3182b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23846c8d7)) (.fork (leaf 0x12e23c44887) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc3)) (.fork (leaf 0x1622b454891) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x158880)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1e238468851)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1e43a855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a24446885) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x16e25c1b817)) (.fork (leaf 0x1ea2d459835) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 54 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x154878)) (leaf 0x1762cc5589b)) (.fork (leaf 0x380400610b816028020) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13225c49817) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1de1fc3786b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc74871)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1f236464899)) (.fork (leaf 0x19226448889) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x10a20c02803)) (.fork (leaf 0x1762d459893) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3045f89f)) (.fork (leaf 0xf21c434865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ba35469895)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023e4788e1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21dc33837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16e2a4538a3) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1a224447889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x19a32c2684b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x14f86e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x2023846f8d1)) (.fork (leaf 0x13225449885) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1da3346584d)) (.fork (leaf 0xf21dc3a869) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xd216424845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xf61bc35863) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x3105209411021441004) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432863) (leaf 0xb0559232))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718a7)) (.fork (leaf 0x115197) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1111c5)) (.fork (leaf 0x1e21c434831) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1f636c6989b)) (.fork (leaf 0x15a2744688b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x19e23c2780f)) (.fork (leaf 0x16a2cc52895) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x153876)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc216428821) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x10b131) (leaf 0x1ca38c51863)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x400608be1782e058040)) (.fork (leaf 0xfe1c43782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1c236464899)) (.fork (leaf 0x13222442809) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21c434867) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1762744d893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2944682d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1e43b857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16a2b452825) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d85f)) (.fork (leaf 0x15e23c4380f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x19231c24847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 23 0 5 (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x173ee05be)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1c21842f85d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13a2644a815) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x124898))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023e46c879)) (.fork (leaf 0x1d22a453829) (leaf 0x12b64f278))))) (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x17a2744a81d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b899)) (.fork (leaf 0x18e25c47887) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x73)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2b5)) (leaf 0x1822f45a89d)) (.fork (leaf 0xd219c31827) (leaf 0x11a884))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1131d1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214426849) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1da2b45588d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1d2344648c7)) (.fork (leaf 0xf21d42a835) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1161f5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23744e85d)) (.fork (leaf 0x15a27446885) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x620b414825)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1576a754c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 55 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(start h 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x181efc5f6)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x16e2644b887) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15a2ac5188b) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1aa32462845)) (.fork (leaf 0x10716f) (leaf 0xc458123c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19226444809) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x9a11406805)) (.fork (leaf 0x1762dc59833) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a432829) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17626c4981b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1dc33837) (leaf 0xd259d244))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1161f7)) (.fork (leaf 0x15e2a453827) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1a62cc4a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17e2dc59837) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 59 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 106, 34] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16c6d129c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1be1fc2f857) (leaf 0x13a25446885))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x116a2b)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0x106a0b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e29c51827) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21c434849) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17a2744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1be35c69897)) (.fork (leaf 0x18a29444885) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea15429815) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5388f) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c619c31823) (leaf 0x119802))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x10d197) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234466891)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1d62b45582b) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x19a31442845)) (.fork (leaf 0x1e21c437831) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e234458871)) (.fork (leaf 0x1c629c51883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1f636c698cb)) (.fork (leaf 0x19626c4788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1161b3) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1c21842e859) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744a885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1de1c437867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a899)) (.fork (leaf 0x15226444885) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1e230458831) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x63e)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xce18c23827) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c49853)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x17a2b45282d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x10a175) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b452885) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15a2744680d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(finish h)⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1736df2a0)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc217c2e851) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c861)) (.fork (leaf 0x16a2744c895) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3346284d)) (.fork (leaf 0x1f21e434859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12e23c43883) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x6604c)) (.fork (leaf 0x1622b454831) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x18ff182b0)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1a433863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x10e1d1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x1ea1f43c875) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xc21741081d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 63 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1816fb2a8)) (leaf 0x1762cc5583b)) (.fork (leaf 0x380400610bc17028020) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x12f6574ac))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a32462845)) (.fork (leaf 0x1de1fc37867) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23bc68871)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23644c859)) (.fork (leaf 0x1922a44c889) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11221404805)) (.fork (leaf 0x1762dc598a3) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a432829) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1161e9)) (.fork (leaf 0x1b62744d81b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1aa34c62895)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023e4708c1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1b63346584b)) (.fork (leaf 0x1ee1e43b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x112a23)) (.fork (leaf 0x16e2bc548a7) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6785f)) (.fork (leaf 0x1a625c4a893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1ae34c2b853)) (.fork (leaf 0x17e2dc59897) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x16fed829e)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10815f) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a25449885) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a23346288d)) (.fork (leaf 0x1f21e43b875) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47a879)) (.fork (leaf 0x15229c52889) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1171bf)) (.fork (leaf 0xde1ac3182b) (leaf 0xbc571238))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12a824))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x60040)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea19431845) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b22644b895) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1c234464851)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ae32463887)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a624c29813)) (.fork (leaf 0x1ea2d459895) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x17def42a6)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c21842c821) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x13225c49887) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1de1c43784f) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x114a27)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23846c859)) (.fork (leaf 0x19222442809) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1201c02803)) (.fork (leaf 0x16e2d459833) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21a433849) (leaf 0x11b886))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc788c1)) (.fork (leaf 0x1da2f45682d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a29442825) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12223c46889) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe21a428849)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x176ee62a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc217c28821) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x16210418829) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1aa2644a885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1d22a452889) (leaf 0x12be5049e))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1822f458841)) (.fork (leaf 0x1de1c43786b) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13222443885) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7c078)) (.fork (leaf 0x1822c454891) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x2b9)) (leaf 0x17a2d45689d)) (.fork (leaf 0xde19c31847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b635469853)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1d2364688c9)) (.fork (leaf 0xfa1d432835) (leaf 0x121892))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16a2a452885) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2344280d) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe21a418829)) (.fork (leaf 0x1ea2f45a835) (leaf 0x157ea854e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1558fa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1c619c32863) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233464891)) (.fork (leaf 0x104a07) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7b87f)) (.fork (leaf 0x1762b45588b) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10a16f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023c476871)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15623c4688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11e21c07807)) (.fork (leaf 0x1762cc51893) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21c434849) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14622c42883) (leaf 0x129822))) (.fork (.fork (leaf 0xb215429815) (leaf 0x42004)) (.fork (leaf 0x1622bc5388f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1a625c49883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x14e86c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1a62cc4d893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1a23346584d)) (.fork (leaf 0x104177) (leaf 0x123896))) (.fork (.fork (leaf 0xb212423845) (leaf 0x2023e47b879)) (.fork (leaf 0x1ce2a453827) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a424829) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x117183) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea15429845) (leaf 0x54028)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234466851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7787f)) (.fork (leaf 0x1d62b45588b) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc28831) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e23a468871)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6989b)) (.fork (leaf 0x15626c4788b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12223c0880f)) (.fork (leaf 0x1141b3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1528f4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742c821) (leaf 0x2023c4608b1))) (.fork (.fork (leaf 0xe210418811) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x16a2744a885) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21bc3382f) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1b235464899)) (.fork (leaf 0x15224444885) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1e22c454831) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002403004) (leaf 0x2bf)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee19c31827) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d2394648a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe214424811) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1da2f4568a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a452885) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ea2d452835) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1508f0)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc217c2e859) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023846e861)) (.fork (leaf 0x13a2644a885) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1f21e43a859) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1f23d46c879)) (.fork (leaf 0x1622a453889) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5e841)) (.fork (leaf 0xd618c2582b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2744a88d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c23646b899)) (.fork (leaf 0x14e23c44887) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x64048)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x158900)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1a433863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x19231c43847)) (.fork (leaf 0xfa1e43a835) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x15a29451885) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1548f8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x380400610bc16028020) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f61f43d83b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a32462885)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023c477871)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1b23244c859)) (.fork (leaf 0x1922a448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x105159) (leaf 0x9211404805)) (.fork (leaf 0x1762d459833) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3045f83f)) (.fork (leaf 0xe21a432849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1762744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023e4788c1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xf21dc2b837) (leaf 0xd159b244))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10d1f7)) (.fork (leaf 0x15229c51827) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x340580a012223044010) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 120 [119, 128, 56] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c68861)) (.fork (leaf 0x16a2644a893) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1da344668c5)) (.fork (leaf 0xf21dc3a859) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19216424845) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1131a7) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1101bf)) (.fork (leaf 0xde1ac3184b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee35c69897)) (.fork (leaf 0x3105208c11021441004) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x5d03a)) (.fork (leaf 0x1622bc568a9) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1578fe)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234464891)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1622b45588d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x19e32463847)) (.fork (leaf 0x1e21c428831) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x3a06c0a813)) (.fork (leaf 0x16a2cc52835) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1538f6)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1c21842c851) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2644b893) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23846c899)) (.fork (leaf 0x1922a444885) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2d459893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a454869)) (.fork (leaf 0x13a26c4981b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235469895)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x128820))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc788e1)) (.fork (leaf 0x1da2f45688d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1e43b837) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2b452885) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15e27c4780f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0xc216428849)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x151872)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2c821) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe210418829) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16a2644a885) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a46c879)) (.fork (leaf 0x1622a452889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21bc3582f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1c23646a8c9)) (.fork (leaf 0x18e29c47887) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf3)) (.fork (leaf 0x1e22c456831) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x2b7)) (leaf 0x1822f45689d)) (.fork (leaf 0xee1bc33863) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239c648a9)) (.fork (leaf 0x3605009912c25044018) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12781e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1d232463849)) (.fork (leaf 0xfa1d432855) (leaf 0x121812))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15a2a452825) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a27446885) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x15229c14827)) (.fork (leaf 0x17a2d44a835) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 100 [99, 116, 36] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15587a)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x1660d419813) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2644b887) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x10317b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15a2ac5182b) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x19231442845)) (.fork (leaf 0x108a0f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23b474871)) (.fork (leaf 0x1c629c528a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13623c4688b) (leaf 0x12c828))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x6a0940a805)) (.fork (leaf 0x16e2cc51833) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xd219424829) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17626c4581b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14621c42883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x116201)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1181f7)) (.fork (leaf 0x16e2a453887) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1a626c4b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e2cc53897) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 89] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x13a2644a893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3346588d)) (.fork (leaf 0x108177) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ce2dc53827) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xf21a424829) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ba2744d895) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3105209411822042804) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5a034)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x188f0a2ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac31823) (leaf 0x119882))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1d239c718c7)) (.fork (leaf 0x114197) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1e234466851)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1762ac5182b) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21a428831) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1c62cc558a3) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1b634c6589b)) (.fork (leaf 0x13a23445885) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x15e23c1780f)) (.fork (leaf 0x17a2d459895) (leaf 0x15369f53c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1c21842e821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1d639471863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12581a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfe1c43784f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19226444885) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822fc5d83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13a26c4988b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1da2b45288d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfe1e43b867) (leaf 0xced96242))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e23c4580f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x173ee02a0)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2e821) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3746688d)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x124818))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023e474879)) (.fork (leaf 0x1d22a453889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c43786b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1da394668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c64899)) (.fork (leaf 0x14e25c47887) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x70060)) (.fork (leaf 0x1e2304588ad) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x2b3)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c31847) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1121d1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1151c7)) (.fork (leaf 0xf21d432835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1141f5)) (.fork (leaf 0x15a2a452885) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1c628c31823)) (.fork (leaf 0x17a2d452835) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(start h 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x181efc2a8)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13e2644b817) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e2384688cf)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x3a05406805)) (.fork (leaf 0x1762dc59893) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ea35469895)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023c4708c1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1dc33857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1141f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1a626c4a893) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1706d929e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x10915f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746c861)) (.fork (leaf 0x16a2744a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x1f21e43b859) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1d22a4538a5) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x118a2f)) (.fork (leaf 0xf61ac3184b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1c23646b8c9)) (.fork (leaf 0x11e22443883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x43)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x18c711620)) (leaf 0x1822f45d89d)) (.fork (leaf 0xea19431825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1e238468891)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1e43a865) (leaf 0xc958b240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d45a875)) (.fork (leaf 0x15229451885) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a24446885) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1546a1540)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 62 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x17e6f52a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1c218428821) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d638c51863)) (.fork (leaf 0x16e2644b893) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1c43782f) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1181ef)) (.fork (leaf 0x17e27c4d88f) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c23644c859)) (.fork (leaf 0x15226448889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2a04c02803)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3045f8af)) (.fork (leaf 0xf21a433829) (leaf 0xb7567236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a464869)) (.fork (leaf 0x1b62744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x2023fc708c1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346584b)) (.fork (leaf 0xf21dc33857) (leaf 0xd0599244))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a22444788d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf21a42c849)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x1776e72a2)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1c21842f821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13225442815) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1d22c454889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2023045e841)) (.fork (leaf 0xfe1c437867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444887) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x7f07e)) (.fork (leaf 0x1e2304588a9) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bb)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde19c31827) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2c45688d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0b807) (leaf 0x1d236464849)) (.fork (leaf 0xfa1d42a835) (leaf 0xccd92242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x19a2b446885) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ea2d452895) (leaf 0x15aeae55a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 43, 75] (by decide)),(up h 100 [108, 116, 36] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x184f022aa)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e2644b817) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e2384688cd)) (.fork (leaf 0x10817b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1aa33462885)) (.fork (leaf 0x10c16f) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23b468871)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1be36c698cb)) (.fork (leaf 0x13623c45883) (leaf 0xf35df258))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11e22c0780b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21c434829) (leaf 0x11c808))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1b235c69897)) (.fork (leaf 0x14621441803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x4c018)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da344668cb)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16e2a453827) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1a62cc4b893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1d638c35863)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 60 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb361678cb28227044c166c2f1193d044e1668113804e044e16581139912044e645811398fe044e640811398e2044e62e811398ae044e5da8c58803f007c089c2cf02270b64089c02902270b94089c2d3022734fc089cd170227348c089cd3d022734a4089cd27022732cc089ccc502273354089cce5022733ec089cd11022733d4089ccf7022733ac089cced0227338c089ccd30227330c089ccb1022732a4089ccab0227044c175c683170100a601482eb85ca339a014c02905d70b4c66b402985b200a60148cc685b30b3c16cc2eb196d0b3e16782d985e23282167c2cd059f0b6464742cd804e0b361678c72804f31ac013c27118d9007e00f80279a2e349200fc027003f0bac00fc029003f0b9400fc2d3003f0bc400fc2cf003f344c00fcd15003f340400fcd03003f0b3400fcca1003f32dc00fccc7003f335c00fcce7003f33e400fccfb003f33b400fcce5003f335400fccc5003f32cc00fcc9f003f007c179cc7305e73224179cc8105e7192c5bf401f98d6007e00f8c6c859b0b64166c2cf059b3234166cc8f059b3204166cc73059b02fc6364027859a009e172802785a6009e014802785d6009e178802785b2009e16780278596009e67e802799fe009e675802799ce009e66b8027998e009e65a8027996e009e65480279942009e6468027991e009e63f802798ea009e01382f398ae3172175c2f105d70bac65142f1992e0bc61448c98859b0b94166c2cd19d10b9666d82e580063372166c2d3059b0b3466c42d399960b4e1458ccc859b00a4166c2cd199100a6179802985d600a665c8029997600a66548029994600a664b802980523262166c2cd05a70bcc65e42cd85a60b361668ca685a70b94169c2d319290b9617882e585ca31f2178c2f705e30bc463442f7a0c60bde8308c5485e70b34179c2eb19490b3616982cd859a324a169c2e505a70b4c63d42e585e20b961728c6685e34184178d05f18a50bae16682eb85b23242166c2d3059b0b3463c42d385ca0b4e1698c6485cb417c172d05d18a10b6616682d9859e31da166c2d3059b0b3463142d3a0ba0b4e82d8c4e859f0b34167c2cb18c10b3682d82cda0b23132165d0590597415c62542c5858a407a163d01d058b2e6480d400b80163b8215fc00b1dbd0aae0058edc8547002c76d42a180163b6214fced700172e3c76a40098012002e5ff800a853b002414ecbfd0015001e004800797f6002a002c005000f2fdc0034299800a0a665fa8006852f001414bcbf3000d0a4e004829397ae002a001c00500072f3400340018002000e5e4800285230004148cbc700050a36000828d978a000a145c00105172f0c001428980020a265df800284e30004138cbbd000509be5cd826f97222eaa136cb9904db2e3c5d442579722095e5cd8ba684ab2e3c12acb991749094e540800a84a329f4005424f94f2002a125ca7700150926528800a848b293c00542299496002a113ca490015087e523800a843b291400542199486002a10bca3d0015084651d800a840f28dc0054203946a002a100ca33001507fe518800a83fb002c0feca2f001107ee00581fb945a00220fcc00b03f328ac00441f7801607de514800883df002c0f7ca27001107b600581ed944a00220f5c9c9000d078e4e1800683bf270400341db937e001a0ecc9bd000d074e4db800683a3262c00341cf9312001a0e5c987000d07164c280068387260c00341bd9302001a0dcc97f000d06de4bd8006836725dc00341ad92e6001a0d4c971000d068e4b480068343259c003419f800e067e4b280048337001c0cdc9630009065e003819792c200120cac007032b257c0024193800e064e4ae800482f7001c0bdc95b000905b6497800282d724b400141699256000a0b3c92900050596493800282c7249400141618f0e000a0afc785000505763c1800282b71e0400141598efe000a0abc77d0005054e363800a829f1b14005414d8d86002a0a5c6c10015051e35d800a828b1adc001413f8d6a000a09ec6b3000504ee358800282731abc00141378d5a000a09ac603000d04ce2ff8006826317f4003411b8bf6001a088c5f9000d04362fb8006821717d400341098be2000a082c5ef000504062f6800281ff171400140fd8b86000a07ac5c1000503ae2de800281cb16ec00140e38b32000a06fc597000503762ca80028183164c00140bf8b22000a05ec491001102ee24780088173123400440b78916002205ac489001102ce23180088163117c00440af88ba0022056c45b001102ae22a800881530024054c4470015029e00480a78886002a052c009014b10fc00540a3878e0012050c3c50009027e1e18004813b0efc002409b87760012043c3b9000902161cd800481070e5c0024081871e001203fc38d000901f61c5800480f70e2400240778702001203ac379000901ce1bb800480e30014038c375000d01be002806f86e6001a036c34b000101ae0b5800880d305a4004406782ce0022032c1650011018e0b0800880c3057c004405782ba0022029c15b0011013e09c8000809b04cc000404b81820012024c0bf0009011e05e8004808b02e40024043816e0012020c0b5000900fe0588004807b02bc0024035815a0002016c001005b0284001402b80ea0002014c06d000100960338000803f0134000401d80960002007c0490001) (ReplayFast.packedGroup 6 0x1176336845d8d461176075883e88b7198c22dc66d17450f0e37883c288b3172422cc5d31745115e5c6845796ee115e3cb88a288ab2e5c22aca1708ab30f450f44538a52152a228c2b305b905f60be84518dc22e0a1e5c21b07950f165c483c597160f163d383c5878a114639f884488970f3c225444f8586113e159844f882a113e3d38b8a889b2e5c226c933089b27ac50f43c597120f161e2881e8897149c2a644498f6611263d3828684ff09fc5c4430b973a0c2e5b3830a888f2e0c223c6f5088f1e2c3944445970a1116530844594b2111638f844584de11163b7844584a21de2221cb6708872dc4221cb9f0883105c2664435886a3e5a21fc4351f2910ce2198fee887b10d47cc443b886a3e6a21cc4331fe110de5c08437939e10de33886a2886b3e4421ac2991f2510ce7f58433853a3fb20e4c1c9170510c6298854887bf1cfc1ef41c997ba0722217c2bb085f2e24217c2bb085f0acc217c2c3085f2e2c217c7a710390ff61fe8fae885b0ff47d6442b87fa3ec2214c3fd1f65109e80484278956402a212c259170d108e5c084238d3e108e35184238366108e08682568843149c2a3441f861e2e7a20ecb6f083b2e7c20ec5290a95106e00384508833028c12a4417893e105e24b826c882b210c5c544138c1e104e3138256850f0a1c5c4441193ba10461f38b94881f2e14207c76f081f1de4207c25107bd10365c3825887ef2e7c1fbc56f07ef0fdc206c49f04d9041e3398107820e2e2a205c8a3171910265c6840996ea228a18bc317172510065c284018ede10063bc840184a2100654b826e87ff2e7c1ffc07b07ff01fc2b941af8dfe06be0d78b8887fb3ea41fec0051f550fee5c183fb8b4a0fee367872a87f311dc22843f78ade0fde05a857287eb097c1fac22b17150fce5918b9c87e3275c1f8c9d906690fbe4f8825687db27441f6c9db04ad083e10783ed8f422e0a0aecb9f02bb2d7c0aecb5d02bb05741f6c16d17450fae5ae8b9e87bf1cdc13743dd81122df21edc7a707b721443f643d996ce0f664d58b2287af02c413643d594c20f5610d8b8287a707141e9c10b04ad0f360e2825687972e0c1e5c213079708941e5cb8507971b5439443c993ca095a1e3c257078f1eac1e3c62f10390f161c883c38dfa09ba1e0ca590783298413743bf8e720efe3a1826e877b2e5c1dec9e5077b273c50e43bb929a2e5a1dccae907732b841dccb89077313f45cf43b787d20ede1f283b7942e0ed649c8b94875b11fc1d6c481075b2e0c1d5c5b50e450e9e1f38544874b178c5ca43a194322e5a1cfc6d9073f1b2c137439d8a560e765988b9e87372dfc1cdc62f0737182c32c43998aea2e7a1cbc25f170d017e5bf805f80b2017e02f839796fa0e5630d8652872715cc5cf439197120e4637883918f52207a1c7c8a317190e364518b8c87172dc45cb431b86362e4a1c4cb9707132e741c4c9ab07132d9c1c4cb2307132b741c4cb970713182c1c4c621071306a41c4c2570713279450e438784362e321c2d05520c900060008f68870700047b3438180023d921bfc0011ec50df60008f60859f0b3c70b437b859e38521bcc2cf1c250dde1678e1086eb0b3c7074373859e383200fc01f1b3d0bde17b8d8886e30bdc6c3436f85ee36121b6c2f71b050dae17b8d8085b30b646b3436985b235921b3c2d91ac50d8616c8d6086bf0b646af4029805235521aec0291aa50b361668d3686b30b3469a4113822634321abc1131a150be617c8cf086a70be467742e585ca33821a8c2e519bd0b4e1698cd0869f0b4c6674095812a3302048c091195d0d360488cac85e30bc464e434b85e2326a013c02718e10d260138c6e85970b2c62f4347859631721a2d05718910d0e5cd8af086832e6c56a433d97362b4a19bcb9111a90cc65c888c6865f2e6429c432d973213fa0d4c1a9065b273412b432b972e0cae50b832b94320cae0d4832b9876095a131c263170d0ca64548b8c864f1694193c5b7007700ec5be43258f4e0c96192832789d62e22192c7a7064b1ecc142c28517110c865c3832190ba0c8636a87e6863f09b418fc52f0a950c76156828486331bbc18cc6f704dd0c56067831581960c5632983158b4e2df2187cb9d06172b7c58f430985ba2e3217ec6f305fb1c0c13742eb893a0bae252826c80033d74000c0011ebd0b3e70482cf8522382a014c2cd005334ec014c02905d50b3608982cd859e0b32014c2cf005300a4688411385f2044e0898cf2859f044c167c2cf19ed0be667582f999da033e06782f997020be630c8b7e819f033c17ccb7d05f3187c5bf42cd9a1e0b3668b8d208227044c166c2e519c5044e08982cd85a6334a089c09502270b346614095812202560898cb0812332a4048ccab011b0234048cb8101231774048c5e501232df4048c091170902360468095812a0be65be82f98bc22e1200fc2f7003f007c6c542f79afa0bde1498d7e803f007c17bcd6d1af5007e16c801f803e35a216ccd5b05b30a346ae401f803e0b6616782d980520b666ab82d99ab20b666a082d99a860b6616c82f799ea0bde68882f785d60bde69c82f39a4e0bce5e98d2885d7345c69142d99a860b666a082d999d60b665e78cec80530b3c014c02919f50b3e16782d985ca3392167c2cf05b30b4c66a42cf859a0b3e16c8cc4803f044c00f42cd8226)) (q (ReplayFast.packedGroup 6 0x3a74753465d9d3a3aa232bc5871d6919562c38eb68c9f16147c646298b0a3e3a313c5831f7918962c18fbe8c3f16047f446198afe3fe2308c57d200118361108e248c07161c75c46018af64102014c0291b3517fe81090268bfb14dc81745fb803e36e21d5c3ab170513b63a284ed8e7609ba0b7c16f09db060413643b989da0ee61dc8b9c896b14a42a544b1896212d625a826c84b32e1c12c45f9970e17e606883968a3b14745ce45f7972e17de4d48b7e8beb084c5c241479706051e3928147828e1c8a2f8c9b316fd17be5c185ef94ce17b63cf87228a032e04280c08d0a03177c280459d970e1676067859d8c2616762ce82588bc3033c2f045eb8b4a2df22f4c5af0bd3167c5d145e796fe179e5c185e78e4a179e402865c8bcb2b7c5cf45e18fc217860c882588bbb08a4137431d863a2e22277c4ef0a45096e0bb825a856b0ab415ac2b50bbb2e7c2eecb890bbb2b7c5ae45cf8e46173e39585cf94b2171e0a5826e8b8b1b742e2c6d50b8b1b842e2cb7d0b8b2e142e2c08903e9170e0448b848b830f0c39545bf973e155e2948b8a897b12f42abc55716c10c4e2aa8313973e0c4e15e83128b7b2e142dec6d70b7b17642c845bb881a16ee03083968b6712345c145b1818e09522d6c7a70fdd16ae33485ab8ce2095a2cec18716f9166e0c38b868b1316245be42bd857a166e4438b888b332e742ccc4870a2d165e36d85978daa1092095c0870257028c09545958fde2e1a2c9cb7d0b2700c42c9cbaf006d16463b78b848b1f2e142c7c7370eed0d765be835d830e09921a3cb7f068f194c1a3c4e1068f185c28542f781f6095216cc22b05b308dc16ccb8905b32b7c16cc3c3103d0b2e68b8d1e803f007c014c2f7005300a4165cd6d1af1009e01382cb85960b661a282d9988e0b6662282d9868e0b6662b82d997623162014c2d9005300a41aec35906bb34a41aecd2706bb0d742c7cd410b1f2f4c6a142218b1e08865c18221844238622c7c58f0b232e142c8c7951c31163e1078e188b0f161c2c7cb8b0b1f163c2c8cb8d0b233ab42c8c2b51d55161e2c38591973e1646756859191023aaa2c7cead0b1f137c75545879d5a161e1618eaa8b0b3e142c2c2971f0d160e2c18585970216167da858587d23eda2c1cfb70b0710447da45819fc616060038fe48aff3fd42bfc4811fe515f67fd857d80123ff22bdc57b0afb2e2c2bed03d0afb0e7481d457ba07a15ee263903a8a6f40a429bd02b0a6f14dc2acc4bd173d14de29b85598ab22e7212fc22b04bd096e119825a8af3182412b4399882e0e622bbcb830aef1e3c1d645759dc615d645a8ee48ae7004c2b9c00d174115a611285688ad71b5439145698f1e2e3224ec49d01ed158e40e8b88892b2e1424ac78f092914e65c5853990be14e22b0c00504ad09063d6824184822e222acd0290ab313b4815455382ea154e0c684168a9b1fbc5c34543a09641322a0c4eb0a3d14e63d384148a6f40a429bc3b920550a9e1538b8a8357012412a419d833a06ae0d5826c8a27144c5cf45359a0214d631f8d028a673684299c6ff1b45121637d8ba289031204242c4850a672e74299ca6f172514ae5d1852b8df614ae2cf872a8a33161c5be4515856614561568515856a14565cf85159712144e56f851086272e7c189c4bd0a210bc618982f197660c6a048c2f1012114465af8b9e8a1f2e1c287c17904c11436771850d918a3b9217acefb05eb3bf417ac2f50a1b0c045d0450b8c5e142e31e8256842b2d845cf420f842a083e1078b8c8a13247c5ca450796b62e7a280c12309ff032c5be44e18caa2dfa26fc4e109bd13f64a48a16867f2e5419fc339067f2ee419f44fb90ca13ee43584fb971613ee1158b8889ef207c5c4426184c22e1a27ac9f314350eb65c183ad8b6a0eb6536872281ef11f407bc3ad172503be07780f781ee09520d2cb9d034b26ac0d2c3b9164506660d28199833209b2272c22b09cb09043f744e3970e138e115826089c30b24270c86717150b465ca82d183a60b460ed892280bf194c02fc05f05a316e45c942c385860b4616884e1971a137e4368b8889bb265c26ec9a304ad040e08184dd820e095226dcb9709b7286c26dc1b7142d136642584d990ca229a25ec4bd09b32bbc5c444d7866a2e5226ac1b504d9134e3548b8089a32dfc268c5b509a326c432944cf85ce0fe2263c4bf098f14dc5cf44bf966212fe2998b8a807b2df401ec063007b01a401ec287007b00f401944bd877212f627a8b9c825b04b45c044b98cba2dfa04dc2e1172500fe03b803f813600fe01f8254896f2e2425bc283096f1ecc25bc241171512ce58e8b9c894f0e8c5ce428385062e22251c5191739127e109849f8436127e5c2849d8daa2e0a24dcb890937010424dc03d0505125e10984978436125e5c284979706125636a876e854b0a945c5449387d2124e1f28493972e124e50b8491927e2e52247cb83091f061c247c18b091f2df4246c5a50e45122e5cf848b96d2122e56f848b90d62d7a244c2e106690e4e5cf839385760e4e27583928247048c5c0447b83f611ee0f6847b895611ee2308b9e88eb08245c6431186222e4a232cb8108cb1a94232cc110d51118e5cb8463942e118e50c846393aa118e4f6825685030a045c4446195461186552826e88bf21d422fc6f5104511765c5845d9702) (ReplayFast.packedGroup 6 0x1ac6824904c868b31641a2443398b210ca215c42b20090ff61fe86b08d6b0ff47e7437b87fa3f221bcc37b06f11ace1bd8fc48d630dec7e5437986f23f1a04ac0951a0d044e04a8112812302540484601a0721802357d0370c0115ee81a857a858b405c16242c7a02a0b1a216cfdd08591ab67ed842c88533dec21446a99ef210a2000cf5b00011a767ac800087073d5c1c146999eaa0e0a1c0cf5307011a4e7a8838086ff3d3c1bf46919e9a0dfa1becf4b06f91a363468f348d131a2478e468d8d123c62343c6871e051a263438efe84430884775468784423b9a005ced300151a16768800a857f3b3c15f46819d9a0afa155cec905550a8e76282a285431a04150429f9d820a82110c221053d1a061108ec286ef3a6c1bb467f9d320dda1bace9706e9197674a837486e73a4c1b946579d220dca1b5ce8f06d51956746836a86bf19541af43539d120d7a110c22106a519561108e8a8c9f39cc34246299ce21a12313ce6f0d0d189673686868c3f39ac34446199cd21a22308ce670d6d183673286b68c07180c35d43519cc21aea110c22106a1180e7318221844239122ffce490443088471545fd844238ba167ce05059d161e70382ce869f380c1a745859c020d3a1a6cdff0699160e6fe834c869737ec1a545819bf20d2a1a4c58106910b4e6fa834884430b4c11045819bee0b4e1698dd88aff3774169c2d31b7d15f66e182d385a6369229bcda905a70b4c6c8443f85a636521b8cd7706e10dbe6ba836e86db10fc1b642f99ae20db2169c2d305f110fe1698d7286d335441b4443d9a9e0da21b3cd4d06cd10ee6a5836686c310ec1b042e59a8e0d82169c2d305c910ee6a482d385a634aa165c2d31a5d044e08982ca86af0d5c16542d39a360b4e1698d0481230b4c6844027804e024221cc6c101210e168288384886b414c1c24345988a0d12219cc4706890b1616285fc858f0b1c29b42c5858a17fa163c2c70d2510b62168610885710ac2be442d885a1862215c42b0afd10b62168438885710ac219442d9fc2187a215cfdf0b0110a6214862487fb0ff4313437b86f6160a1bcc3790d3110a621d842887fb10d4215437b86f60ff21bcc379085910ee21d8fa6886b10d47d2437b86f63e8a1bcc3791f4110ee2c3843a886b161421e437b86f610d21bcc379087d161e7c186288b0b3e04327437b9efe16121bccf7d0d390a7e75f829e86ef197430143758cfe19521b9c6810cad0dae35886ac86bf1acc2c343538d520d4e74386ae86a3397c35a42cf859e18321a7c37b0d190d361bc869086970ddc35e434986ea1afa110c221069337cc1b942f99ade0daa172cd4506bd025604a82f885a70b4c1a94095812a0b92169c34906a1025604a82d286930d3c1a4ccbf06930d341a4cc8306950d161a48345868a316a3c4c5f117251e1e8278787a0a20e1201ec0570079173e2e78b8280bf017c5bf4463877a118a222c71d088914062f185008beb1b542fa459d8c2a16723c2c25f170d0ad615982b484b7096c5c344cf800e133a247c179091d136626c8b8c892f089424b43f9800e0fe23c1c8a317190f6e1ed8b8687b30f645ce4097811a025a28bc48114e512fe28b8b9c825704ac5c044bd897e12f20fac1f517091e062288b8c8eff084c5c240c38006030a028c27100a10aa61548b8a84fb09f45c4456f8ade2e7a3bec84717151de64538b8c85230a443c447778eee2e123bac77517091dce3b98b848ee322ac5c646b9914a2e32146c28d0d711dbe41e8b8a8edb20fc5c5433b86762e523b5c51717391da65ab8b9e8d4b1a945c04037806e2df2019c03316f91d9640c8b888ec32c7c5ce4755908a2e2a3a9c7e9170d1d3e4108b888e9b207c5c4474990362e223a3c7ed170d1a863508b808e87287c5cb472d94362e5a395ca21172d1ca650e8b96865b0ee4196472792422e52392c00513951c8e48e8b948e370024544460580061812388c29913191c2e4728b9282830a340a045718ae22e7a384c92317291c0e4748b928def001c520425d84ba2e1a1a1c3b906851bce3948b828a4314845ce451b8a362e7228fc51f17391bbe5908b9c85bb0b745c646eb8e4a2e0a372c72b17051b8e3918b828dc31c9c5c146df8ef22e12351c6a317011a7e34f8b808d4f1a9c5c0458d8b1a2df22c5c58b16f9049e0938b808ca7194c5bf465b8cb62dfa369c7e7170d04a60948b8086730ce45ca4125824a2e0232cca17172d17ce32c8b7e807300e45be403180622df2145c28b0be51b464718b9284a723845c9422984a608a22d4c2310b531ee45c4414d971605360a5814d829a2112263c5a916fd0e76263839d873a2e2a367ca630d9f296c13746c9852e25e2363caa90d8f2a9c5d146c5973a1b16275851c845308a42e34559970615661e1872887730ee42ac46c3970e1b0e30a832088cf0a74233401f803e36da013c027190d1b060138c848443088470d46bf8442387235ec2211c3d1aee73a8e788d6f39d473d46b59cea39da359ce9d1d411ac674e8ea28d5f3a7474f45878b0e3ac2356c5871d651aa62c38eae8b0b16147c5469d8b0a3e222c1c5831f751a662c18fb88b0316047f3457f8afe3fda2bec57d1ffd1a4e81090248a6f14dc816457b8af640fa348c2211c411a361108e228d1339d473e46879cea39fa342ce751d011a0674e8ea48cff))) (q (q (ReplayFast.packedGroup 6 0x84c5c6448b8cc2122a3b2c5811c6119be3b2866f82661d32333c6650ccf19bc5d142e39dc60b8e1718ee483af375c0ebc1d71ba9122e3338ba2811f0b84047c08f00610446088848a914b078c12b44858dea1212245c10b0ac50b2637a82c98df6116a107c799041f083c5c2418b90ca062e27d818b9716062e1648284809f105c027c2eb0915007618e801d8506007600e804f809e2e820bec17d0317062c5c348a3892622764d58b9685e30bc45c9489b972e226e1e48818912b2e0444ac5d9112b184c34f4891972e224649b8658911f2e5c447c3c90e510c462db865280fb0c5c03ec07d0621222e5cb888b9032222e49c8887838a0caa440c2c3173d21fe6eb887f89da375243dcb9310f70d6c18848739712138a436cb8110db2744436c1e30d4d1f065cb87c1927e1f021eec61507bb186c1eec3dd1701219e63f886780b63202430ce2710c30904714483f9eea20fe79e883f8d2620fe7b9883f907e218621488618d5a21867eb886186f621867e0886194063f0a423cf31108f3cbc423c843108f23d4315c62b108f18d412b4845a0162116175900890873cc4421cf2f1087206c421c8ef1745206640c8b968b7f218c2dfc8710b7d21066d18841834e368211ecb8b047b073411ec23d055120fe7bb883f9ee620fe214883f8d5a20fe7eb883f86f620fe1fe883f9f8220fe7e1883f9ee220fe500883f8d2220fe5d1883f90363cda41ec61b107b169c32943c993da0f2241acb89106b09f4070c5f301b3038406cc0d904a913565cb84d5926e13561d084d582da2b1a0d7c1af09a920be1498460905302b413648258d3e20962f085908fcf1ddc3f3c58f0fcd208e5ce88239596208e53084b290432e0c410cb9d10432964410c76110430914379481f92820a2a40ec5cd103b0efc3ba45eb819e17ae06585eb8bd6194a07ccd2901f303e4693481b9e62206e47d8f2e85ff3bf417fc2ff1df502ce14180b381660a1a40cc729103330dc1d0448989122e521e6c11b079916265be85898b122066604858c902f2b7c2b1480f8a16203e573856290132e14404ca8f10131cfc3b947f791661fda3fcc46904d91fde06787f7819614623f7c22d04c115e630e85788f9f11a43e7c47104d91e2e545826e8d6f402c35bc461201110fe5c1843f8d9e0eaa1b0c26f06c31ebc1b0c7370ea90d262598349843a0fca042c085050d009e0338027804e0d2621d834986de0d266cb834986c20d2617c83499b8a0d2630183498b020d2635b834986e20d266cc83499b5e0d266e5834980520d261b483499b6a0d266e683498d760d266f383498b0a0d263c58349887e0d266f183498b060d2671d83499c6e0d261a487cf9ca61f3e72787cf9c961f3e33f87cf8c4e1f3e30f87cf8a6e1f3e32787cf8cba1f3e32b87cf8caa1f3e3cb87cf8d021f3e15587cf85461f3e77987cf9dde1f3e77687cf9e1a1f3e78487cf9e0a1f3e79387cf9e461f3e78f87cf8d3a1f3e7a087cf9e7a1f3a3f6c2ed08351fae173841a8fd302d426647e78e7e09ba316c62d04ad1f5e79887d791ea3cba3eacf0f0fab3c2c3eac79f0fab3c9c3eacf230fab3cfc3eacf3b0f9f1a643e6c6930f9b3dd43e6cf730f9b1e8c3e6c37b0f9b3f5c35647cb90be1f2e43585be8f9314943e4c52f0f8b2e7c3e2c86517151f0e43787c390c216fa263c0af04d9016e02d84c7898e2df2062c0c50f87033412a47c187421f060e1832a8f7f0ebc3dfc9ad17391ef61b28b928f732dfc3dcc5b509c117562ea8ba286fb0df47b747ad9e363ce2346cf1b1e6518467748f0084430884783435f9dd23c1a14fc35f053d0d4e1a9829e8a6f391c30843518a6e0d42344ce4706a10b4e1698e2c86930d2471946879b82376a1b6c36d1bc1180e6e08de08bff364c6d342f99b2636b2165c2cb05f10b9617282f88bfb1a342fec6890aff1a1c110c22105430a841afc35f0afb180c29bc5ff087f17f41a4c349087315fc1b6c57d00cf0db429b403d80ce00f21b6c43f06c30db4165c2cb06c1009e01387ac812b10e404a47a588721e92089c439022510f621c843c8f6f10e43d6468d88721a32344c4390d111a1e21c8686844310e411042a188720a821afc43906bd180e21c86028bff10e42ff45fd887217f21a4c439069115fe21c857e8afb10e42be4537887214da21fc439087d0db621c836c86c310e41b0409188720242165c43905951ea621c87a88c93223c57d4645940a235a29eca050c911416556895889772bd44644099897602621d9c505076514ee29e853a859b2cd4322411382260b3221ec11308791eb60898d3086af0d5c21e47a982261ea23d2c3570f4902460488d2c812b025469647a9812234ca3d2c0951a650b2e04a82ca8c03180482346af8d5e411a162d01105891ad680782c4885b10b480346ad8d5a401a214c4290d691aa635486b48f4710a47e647a18d523f32000cf4500011a767a2869c8f3f3d0c34e479d9e263caa3cbcf111e551e567898f2c8017002c77c468580163bda327c6851ded0dde32783768c5318a41bb467f8c9e19fa3c6c6290cfd1e2e71f8e568d8338f472b46bf9c7e396235ece3d1cb10b3e6f582ce8d7737b416745879bda161a2fdc5fb1ba5007e00f8dd086d317ec6e842cd859a0da21acc35906d110f6166843c8d6f0d6421e40918122347204ac0951a39) (ReplayFast.packedGroup 6 0x8e6f78023844a008e10480238446008e80980239ad6008e21a802385ae008e15e80238576008e15c8023855a008e75e8023973e008e35880239716008e741802395be008e357802390a2008e42a80239cba008e35a80239c86008e6a18023804600961e88025972e00967e88025918a009604c80258a0e00964fb802593e60096012802f9a0200be06b802f851200be04b802f805e036e06f80db8e2e036e18c80db903e2e8a06bcdbb01af2e0c06bc8e301af363c06bc02901af36cc06bcdcd01af379c06bc58501af38e406bce5301af189406bc65d01af007c06bc2cf01af1afc06bc78d01af1a0406bc00b01af0d5c06bc37101af366406bcdaf01af372406bcde301af160c06bce3501af393c06bc61901af195c06bc2ab01af3bd406bc79d01af24ac06bc2f501af2e8406bcf0d01af09c406bcf2701af1a7406bc0d701b71c5c06dc31901b7320406dc7a501b710ec06dc36f01b7365c06dcdab01b7371406dcddf01b7160406dce3101b7392c06dc60d01b7195406dc2a301b73bc406dcf0901b73c8c06dcf4101b71a6406dcf7501b71e8c06dc6ad01b73f5c06dc37b01b73dcc06dc69301b73cec06dcf3101b7210c06dc8ff0515035e6dd80d79b1e035e01480d79b66035e6e680d79bce035e2c280d79c72035e72980d78c4a035e32e80d7803e035e16780d78d7e035e3c680d78d02035e00580d786ae035e1b880d79b32035e6d780d79b92035e6f180d78b06035e71a80d79c9e035e30c80d78cae035e15580d79dea035e3ce80d79e1a035e79380d78d3a035e5c180d78dca035e01780d78b6e035e40d80d798fe035e79f80d78f4a035e34c80d78876035e7ba80d786de035e3d180d79b2e035e35680d79b56035e7eb80d79b8a035e1bd80d79bbe035e7b980d78b02035e34980d79c62035e79d80d79c96035e79180d78c1a035e4678f08804b0364012c02501af025c06bc289174102665cb80999692026617580998e5602664a184cc812f2e7c04bcb83012f141c04bc9f7012f27cc04bc02f012f1c5c270402f970600be148802f8bd21b92012c0d7005d008e5c980238526008e1aa8023970a008e5c18023873e008e2a3802392a2008e0918023804a008e5d080238046025e1b28658805f036c12a40239726008e26680238fd2008e1368023865e008e0588023815e008e29f80238132008e04b802380aa008e18b8023805e008e011896184c6258613380508933022c244412986ca1962012c123004b0094094435586aa126246bc3e50a890d860fd8361857a0d86156836197160d861b088d78e6e235e46b839692bf0bac4afc41712bf013c4afc51312bf0af4184495d90be22b21ccc399173d25465c28951814625462988951825225464a88b8a92b71a1c1694259819e096630d825892b3032c212495190aa103a3d4cd170f5125362db894d8b4a251e5be894785c200c24a2c2fd0de524f64288b8a9277124c2a2493193562e5a3ddcb890f77147c3ddc3b90f7713dc3ddc3910f7524be4d7892f935224be3b5892d88fa2e4a48dc6531237246c270492b9eda24ae4a18f6a92530a4c20b49279716249e1ef875486270e7418942318462249e3e88396924b2e24492c391124b1d343ddc7bb072d248e1f28b94857b0b0c15e47b587861ed63da874c9243212c5c5425d82ee0976116825c923f2e7448fcae50ec124760e1842e88df11e4237491b8216246e0d9888e923305cc20b491782ee098a46ccb8311b323643794915973e24562758915845a0e62086c69f021b0434351491183e21092311cb810c471764311c6230d3d1fbe0b987ee921f084c5c6482fa01620be417900891eb2e5c47acfd111e920be41782ea83ab075415348ed91da2e5a484cefd12132fa477d49079dc6241e1778ee4920b2e34481c2bb05b923f615682dc8d9b1b342a646739a5219ce3398d268ecb19543b2cddf0ecb1d9430648fb9c62392a465cda31197232c6d048f79c4e23de1188e288ecb1d9472544059f8210167e18403880a100e201825491eb23143ea48f19e6223c65f88f2e91db27dc39648e987921cb2473cb8711cf05fc21248bb9dc622ee45d8ee488df11bc136436186c22e2a2e0c5c11705239652a88e594ba09ba471cda311c70bf46d042fb9dfa0bee17d8efa91c308945c648df84262e3246dc3c31711236660686e4829b053413748d784621d5236dc17d0db71b6c5c248d58d36048a24cc4990999234e5c188d38dca234e37188d394ba0f0a468c235072d233e32a88cf85463bc2191cf3106470c8c79748c990f2232656f874c8ceb392c464466b8cea19aa465c2fd119700240d748c98c1a232632a82a28f9b0d7c3e6cf250f9b3d043e6c6990f9b18443e6cf210f9b3cf43e648c784362e32335c1030cd719ac463c29904ad23167e088c593f23f0a0f9c08d03e707cc2c848c38de6230e114877691830e7c379488d94b21d82383c2290e991c16379870595ca0e7a15ec2bd173d19263838704868722341a1c649068522fe45f8256879b078c1e647058e0a09ba45fc3c9117f2b741f548b9932222e64ce85aa916708c4459c22b0ed922be11888af84561052258d00b096312c480444a1972e12864d384fc8933128424cc49904d922ae5cb88ab973a22ae4c888ab8ec222ae0e187289153176c35348a78cea229e33582568cc3)) (q (ReplayFast.packedGroup 6 0x94089c8d71729009610380259712009610d8025970600961098025970a009600e802596fe00961128025951e00962a5802587860096379802595fa00961e08025804a044e4928113857a044e3e582dc812f002c04bcb89012f089404bc21b012f2dfc04bcb83012f084c04bcb85012f007404bc3ad012f2e4c04bc931012f044c04bca97012f2a3c04bc3c3012f025c0c5c6e5031712040c5ca5903170f040c5c5a50317062c144c29305132df4144cb9f05132b7c144c3f3051309c4144c95f05131334144c36508a9062e240818b96fe062e498818b844a062e10d818b9706062e109818b970a062e00e818b875a062e5c9818b9826062e2a5818b8a52062e5c5818b881e062e426818b8612062e2ad818b82521332005c00b0317235c5ca411391ae2e5200fc4991729002e112800b8436002e5c1800b8426002e5c2800b803a002e5bf800b8016007e07b801f875a007e5c9801f952e007e547801f9826007e2a2801f8a96007e498801f87a2007e1f1801f972e007e144801f8de6007e371801f803e044e2d2811395fe044e5be81138196044e0c5811385ba044e32c81139286044e26681138fd2044e138811382260b3e116829182ee09920c5c2bd03170aec0c5c18b05231774288428984260a265c28289972e0a262a2828987c60a261e8828996fe0a2649882898a960a266098289951e0a2654b8289844a0a2610d828997060a2600e828980160a2607b8289875a0a265c9828987820a26583828985260a26012828983160a2616e82898cb20a26485828992860a260178289899a0a263f48289822609c60c784ce83170d840c5c2ad03172e2c0c5c85103170e5c0c5c269031708bc0a7c523029f0e8c12a401f9706007e5c2801f803a007e1d6801f9726007e594801f8de6007e1dc801f848a007e1e1801f85fa007e291801f84de007e1d1801f804a007e0a5801f84aa007e36f801f845e007e1cb801f863a24f2005c21b00172e0c005c21300172e14005c01d0017235c005401d8dae007627f859680170074005cb950017084c005cb8500172e5c005c92b00172dfc005c93100173e7c005cfd100171514005c3e300170f44005d0030017410c005cc1300172a3c005ca9700173d1c005d0310017086c005c2250017404c005c43500170eb4005c82100172e4c005cf17001721fc005c26f0017002c00fc481003f09c400fc435003f404c00fc21b003f084c00fc225003f2dfc00fcb85003f2a5c00fca8f003f304c00fd043003f400c00fc545003f0f4400fc3e3003f3f4400fc931003f3e7c00fcb97003f24ac00fc3ad003f2e4c00fcf17003f002c00fcafd003f120400fc293003f152c00fc01f029f0b740a7c659029f250c0a7c4cd029f1fa4089c41702270bac089c95f022709b4089cb9f02271444089c0ad022702c40c5401f8526007e240801f857a007e15d801f8a22007e5cf801f85d6007e266801f86ca1152005cdef001736ec005cb830017238c005cd8f001700a4005cdb300173734005cde700171614005c01f00170b3c005c8f7001738e4005c6bf00170094005c29300172e14005cd6b00171bcc005c6e300170304005c3c300170c64005c14b0017053c005c5b700171694005c5af00173974005c6df001710cc005cc7f00172df4005c7dd00171ea4005ce4300171094005c3970017044c005ce530017063c005c22b001708bc005c37100171894005c84500172e2c005ce8300170954005cd9900170ddc005c65d00172134005c85500170bec005cdaf00173af4005c3090017350c005cdc900171a04005c2bb001710ec005cde30017002c144cb9f05131ac4144c36f0513160c144c79705131abc144cd97051338d4144c6b5051336ac144ce4f05133714144c6190513377c144c65705131604144c2ab051338c4144cef50513392c144cf0d05131834144cf2705131954144c69d05130a8c144cef105133c24144cf2305133d04144c699051320fc144cf1f05133c14144ceed034b3b8c0d2c2e91dc90076109801d970a00765ca801d972e00765bf801d92620076609801d951e0076818801d843600765c1801d844a00760d2801d896600761a4801d87e60076240801d94da00761e0801d873e00765c9801d803a09c632c8271921609c601780f385ce008e0c7841a803b086c00ec225003b2dfc00ecb83003b2e5400ec213003b2e1400eca8f003b0e7c00ec3c1003b009400ec545003b0f8c00eca97003b082400ec223003b0074011c02301e70b74079c84d01e7215c1fa40db816e09b206bc31701af02dc06bc177098d02665c980998b6e02662d2809990f602661708b7c812f2e0c04bc70516510076536801d97260076240801d970a0076547801d982600761e0801d873e0076149801d86aa0072017cb83005f2df4017c5a5005f0fec017c14f0b1500965c18025819e0096065802596fa00962d2802587f600960a78588803b2e1400ec40f003b1b7c00ecb8b003b13b400ec2ad003b08ac00ec2a7003b0aa400ec2dd003b03cc00ec8ad003b1f2c00e40238426008e5c280238eae008e47b8023972a008e24080238436008e5c1802394da008e5c98023951e008e1e080238526008e1aa8023908a008e78b8023873e008e54b802390fe008e5bf80239262008e7cf8023a006008e82180239826008e7a380239a2e) (q (ReplayFast.packedGroup 6 0x1f863f084248ac319042b0c56101b1179e16d85e796fe179e26885e7973a179e2da85e78ca6179e1d785e78ed6179e46e85e7912e179e46a85e7838e179e36d85e78bce248e5c489238d8a248e5cf892389f6248e24f826091f3033c47cc615072d23de4738b7c91eb217c47ac86511eb2e2447ac4eb173d22ee5c488bb845a22ee13188bb80a60a12443c69f110f076426945e187da1a8a05cc10b017109665bf825989a2096612c85e184360eb21d0c893074304f41d0c59107431ddc1d0c0eb174509662f082598db6096612c8b7c8173221c1d0406380c602e2086cb97021b1a8c086c10d1175170e42c85c390ae170e2e18b8091e7216c479c85511e71e045c5448d891a2e0a41ecb9f107b14942a547d585861f5615d87788f9b1e3c3e6c47f17051ea641e8b7e89332e1c24cc18711c108ee24c823ba00608ea35dd0030d7712643e64435893210d680188f4830b400c0c2c4990fa9009e0c280278932009e21a8027a006009a1fec49907f90de624c83788bfb10d42fec1850bf915fe0c2857f886a15fa150c185054310d4150457d830a15f621a857c887310d421cc1850871019e0c28067886a019a1acc3590d75161e1ac8586812b10d404a47a5886a1e92048c43501210dc621a87a886db10d41b6c18506d90be60c282f8859710d416542f385e60dc23dbc4350f6d1aa624c86a884430614110c435044110a624c8428885b400c21645ff830a17fa356d0030d5910ae801842a8f4312643d0437b89320dea359c4990d650d460c28351886a0d4214fc435053f061414f48f1830a365a475c1851b3100a60148db491c325645c348db80ba1b8a00ec01d11b71b545c341d9823607660ec825691ab120446ac2bd11ab0b7446ac89711ab071c37143af875e1e22467c7c90a9522ee32c88bb89b622ee39688bb933a2292414c0b51051219e0098ba0907f033c41fc0cb0d49207e11287768fd72e043f5c5ab0d491eee5cb87bb92721d0a3d1c73d0f471cc45d1408b81161e8e1f281228eaf02343abc5df0e57248c091470596fe1c164d587058c42223a37bc8f30def23ac5d146bf8a4e1afe1e8854e87af11ac13640b981720f5a346cb750d1b084c5c645fb952e1bda2eecb810bbb1a9c2eecc170d3d16de5bf85b78c2616de2d286528b53142c2d4c2570b532b9c217458b9e62162e47c8f2e8b13152c2a3c52504d914fe0e2853f827e14fe12b853f93c62e8a239c4730fd50e565bf83958b4a0e52283c2070ea9016e5c9805b8076016e019805b80b6141e45a825289ff1a4427fc37f087b131c34643b587ca0ed61da8b9687eb1a941b4c3cd0e5108de11b83698b522e2a1acc02906b30da41accdbd06b336ec1acc3f506b336841accbdb1b450bce21a82f3887a0bce6a182f39a820bce1798358898f3d1c263c8f11e9112667ce84998932131e5c984c79f3e131e3df8b9689333e7424cc5f11f3d00a60148185893206165be8185898e06165c181859b1e06160c28d8c8933126427fcb8509ff363c27fc6ed1b19131e6c684c78db6363a24ccd8d093305f46c7443596fe10d6640843598fe10d643384358b6e2e0a1facdb30bf50d663db835885c70b8c1fac8bb17250fce005831c86cb1e3c4704361811a23521abc5b50ca50d265c183498b4a0d2636b86e2863b0fa42a2431390ca22b217ecadd0ec1002e00582fd85fa0c4e54a8313972a235a17ec21317090b3e5f7851e84770ff411dc42d04773f5c11dcfd904773f4c11dc8c50d650866680821981b2340a005c00b040f0e742a5400b8426002e5c2800b859e002e04b800b96fe002e10d800b9706002e112800b8016081e5ce8207803a081e07b82078a3e081e3b582078772081e03f8207840e086617e8219971208661e1821991b208663728219972608662d28219875208665be82198a8a08662a58219819608661e8821984aa086610c823b85ba08ee3e5823b8e9a08ee456823b84760c4e42b839684332e2410cc3c30433147c10cc2bd04330c4c10cc7bb0433086413742fd85fa0c7646b8b9485fb002c17ecb9d05fb089417ec21b05fb2e0c17ec21305fb2e1417ec01d05fb2dfc17ec0f705fb147c17ec4f105fb081c17ec76b05fb01fc17ec2cf05fb025c17ecc1305fb151417ec54b05fb0f4417ec3e305fb2e5c17ec25505fb24bc17ec0c705fb08bc17ec39705fb099417ec2fd063b089c18ec26f063b052c18ec6df063b214418ec857063b2e2c18ec2ad06110bf65c182fd970a0bf600e82fd91b20bf637282fd97260bf62d282fd96fa0bf607982fd82ee0bf613682fd8fd20bf61b28658840f086c103cb83040f084c103cb85040f0074103c2cf040f025c103c225040f1bcc103c20711b50b3e54b8024840f086c103cb83040f2dfc103c225040f084c103cb85040f0074103c6e3040f16d4103cb93040f1694103cb7d040f081c144cb9505130f9400fc35b003d081e0058207973a081e11282078436081e5c182078426081e5c28207803a081e5bf820781ee081e28f820789e2081e3b582078dc6081e2da82079726081e5cb82078752081e1d782078b4a081e5be820781e6081e065820780fe081e2a282078a96081e1e8820784aa081e117820784ca081e32c820782ee081e4a182078fd209b20c5c317022702dc2634097951e009646b8b948017025c005c00b004b) (ReplayFast.packedGroup 6 0x1f2c2a549b5970626d63ee8984936703f4269416182c22e8a4d8cb83136311fc3b549ad841e26b6105838c82431044090c1210d3d02f615480bd817a0a92475cf1711d7242478a451b89e6146e1d1851a912f012414147c5809204b20a5c6df0297052c20040c981a603223bec20f0dc503c609680f1970203c64b680f184aa03c607884148673149c19cc5310f89027e04f83388eaf2e2c3abc3df0eaf16ac3abc77d0eaf30b43b6466b8cd61d5e15682a88bb717643ab44ed89da176a095c529124d048e4a68b9280872e04021c123008704b4021c12b00870f8c021400b87d2002a2a3cb810a8f10443f544f996fe13e64cc84f98c7a17ca215c56f085715c4215c4f90a8d0e8644b83a0858b10ac16240298052373a376c0291b990bce17988ea8dd327ac374c9ef17450646376819196fa06460c886e98dd22e1a45dc8bb170d1d5e3ab8b80925f26ac49747e78fce2e1240ec81d170926764ce8b868f331e645c04915922a2e72228c45117190f9e1f38544813316d404c425d84ba2e1a3f7c7ef170d23264648b8883e7083c0f9451996fa14663098518934f2b3436449a38a5a153a4d0c4f304a9176e5c585db8566176e29482a68a33169428ccb7d0a33176c28c499d90a616b23c5ca910f15266e2d28b7e932f0d144cbc0150865260678f89819e4226064c08f16932b40c44cad0430d5d26465bf89918c2a264626e835687df27a41f7457585c615d62ba8b948f33185434f42258f320892107c20f044b08945c6498f971a263e42f8778931b2dfc4c6c5b50bcd262e2da834693132e344c4c86b0ef10fc61f8898993ae2e524c3cb9d130f2dbc4c3cb9f0a810cd65ca833587c20cd24c2c20f130b086c1c649839c4e260e11b8e2892b325645c145a78196169a4c0cf1513032424308497f971225fe28587488fef1c2c3fbcc310da1169e5be85a78b4e1fda4bec3c312b11fde06587f796fa1fde2ef87f685ef03c417b497b870625ee4a8897b9ee625e63498979870225e62638f3692ef20843f3497582fe25d60c886f2902f205c5c44973800609521d7cb9d075f0ebc3b54043808609523a7c74d0e9f07443a749718bd213824b7c3d1086125b65c0896d824625b6096896d87c603ba4b5c00904d901fe3b5807f80fe147a04ecb7f013b2e5c04ec9a9017101ee5cf807b89d601ee117807b845a01ee04e807b84aa01ee03d83f6885b0d6c216c47d099910a63cf84299e7e10a634c84299eea10a679d84298d2610a67b98429885210b679b842d8d2210b67b8842d87fa10b6216896b9fae3f42083c7b7020f1e94083c1070431040e69481039a4e040e339810382062e2a234c26d08d311a44b5c4e70a3d256e32a895b86d6256e742895b8d12256e3a0895a820f34a4083c1071a4d25a616389699faa23c6215900c80332df400cc34500330064219436f86de23c2011c47100470bb40114967802e030a48ac4710a3d0276116809d973e0276275809d922a027604e83f6906f3a1441bc8371d05259649a87428e83375c3a0c7411ba925467ba8951885225461bd895092c7185c12b496188aa2e7a4afc245073d2566375895998321b82483c991120f267412b42e3920e0b8e1718b7c8193032412a49519fae1ab2324cda30c9319246d043b387ca153a0aac3b302a9250e1e48b9e8173194c05cc0b909c1042e329810b82161382430ce2710c338a4430c86112871ecc5c541e79bae079e6ea81e78e82079e0f38b8a927b2e2449ec74f127b30a43a4492b88c21da23fcc7f9124b1334492c8290a3d248e23488dd89e2147a46ac49f07e5224e00b8b7c91173f5c445c2c511173f542154865a026219621386b48fc32e243f0c7a70e9d08ee0d78da082b30ff40acc23b02b33f5c0acc6b502b30b140acc42b02b3402c0accfd502b32cfc0accfc30d65055e0ab815982b21dda2f3cb7f0bcf18543294561876a15121f9c22507e7086c37142598c621582045c25901172dfc045c3f30117022c2f3cb75172d022e16d808b819e022e2f3808b970e022e30a808b8c36022e5c0808b96fa022e04587e1972a1f8649c8b968bcf2e742f3c8a10bcf0eec2f3c6db0bcf2e5c2f3cb770bcf2dbc2f3cb9f0bcf03dc2f3c4cd0bcf147c2f3c5510a950fce5bf83f38b6a0fce32983f398662e5a12ccb7f04b30b6c12cc25907e72e1c1f9c5b507e70fcc2f3c4e10bcf194c2f3c3950bcf042c2f3c0cf0bcf18542f3cb7d0bcf2e042f3c08b0bcf2e5444543f398662e5a12cc20f04b32dfc12cc25907e722b41f9c5b507e70fcc2f3cb850bcf216c2f3cb810bcf0ed42a243f387e6179e5c085e7876a15121f9cb7f07e716741f9c65307e730cc5cb4259912e09661f9825984b22e721f9c5e707e70b6c1f9cb7f07e716d41f9c7e107e713841f9c8dd07e7225c1f9c5b507e70fcc432c92310cb2e24432c80510cb1b6c432c21b0dc90fce06783f3912e0fce44983f389f60fce43283f397160fce36d83f391aa0fce47c83f384260fce03f83f397020fce5c283f387e624960f98925825a2496091892580e603ba491c89712472e7c491c4eb11ab16d446ac6db11ab2354491c21b12470eb428f48dd8bce237616d88dd96fe23762da88dd912e237636d88dd84b2237646a876a8db7033c36d47e1819e1f862da87e1875e1f864d887e18ed61f8646a86db8db6))))) (q (q (q (ReplayFast.packedGroup 6 0x84631082118c1608465c182118ad608462ac82118ca208462cf821184220b463a182d185a2286e3748256871722741c5456b8ad62e0a474c8e9172d0a9e02b82a780c20a9a474cb6b11d127464f889d19e1e274678589d19e52274679f89d18d32274600089d192a227460c289d19ee6274647589d08bdb17b45c145d58baa0e5a50cc4df0d7102160428284942f2e5c50bcfd1142f23144bd423b8476368a50acf0514273c7c4bdc9f112f528465bb88ac829b09240a644ff8f5a13fa507c1d7141f21fc5c2498385e6260e6b6898385c6260e0d2898393e2260e6d789839b92260e6f189838b06260e71a89839c9e260e30c89838f4a260e21d898386de260e6d589839b8a260e6ef89838b02260e71889839c96260e306898386e6260e15589839dde260e5c589839d0a260e07c89838caa260e04a89838546260e17289839dda260e2ff89839e16260e34389839e46260e16989839e82260e34489838002260e1a9898386be260e78f897b9e7a25ea430c0f3108914ae2958b828ddb14d4376c2191711161e5c28587881e161e6098776834f069c2c3c6f917050d6601483598b0e0d66376835997160d661ac88618e8237c2376c0290ddb161c376c3590ddb075c6f7402985e600a601486ed9b5e1bb643086ed97121bb63768983908236ea430c2f310c300a4430cdaf10c31bb42bac5331b790b8e43082e393062e1a0d2c575034b2e4c0d2c2e3034b06945ca45879bce161a373c6e7141f2b2c36942f39ada0bca505c7a5141710ec505c36714173504505c0f901290f6e5c383db8daa0f6a47dc9f111f72e1c47dc86111f7390447dcddf11f70d3447dce3511f7393c47dc61911f7195c47dc2ab11f73bbc47dc18511f73bb447dc2a311f7195447dc68711f7183447dc34b11f514365bf850d84ae1436285850d932613820d2c50d034b06945be46ff8dfe119a073c2fb01cf0bd4073c0e704a9023e0478b7c8e231ba43884a05940a282e0038844941321943574a078386095a502d00b140b1adc502cb3b140b2d041c846f78dee1c9200dc3450037006c2194a039f82280e1f78fc28cfb19f45c546e197121b865c586e18f4e1b863aa86e197061b8639f86e187be1b861e286e187861b8610e86e08a4313a42904a018b0628061a689ff9bde27fe0eb8dde92133c3c484cf2712133ca4484cf151213242478445f78bee02e24c6cb7f131b26a44c649fd970627f653489fd8f2627f636a83aa89bb18bc26e49e3819e278a18ac9a9062916c606885b093e33db44f8c3bb1ed527be3b489ef800e11824f5cb8313d72e144f5c6d513d709442ac49e985ba27a642f89bc92bf1b8c4afc95f12b12576426895c93c7185421249e182ee09b20c8c3b9032312040c8cb070a3d05f60be819183222e124e0cb8113831a7c4e0c9c108c916e62dc8b7e93a33c144e8c69313a33c9479d4945928a2e0a4a6c5290a9523f647e8b8c8f0b16fc3c2c7a30aad1d965c587659d061d963a087648e572e04395c9d70f0916a615d85a98b522e22018cb7d00632534018c0310e572e54395c2e90bf513b65c284ed93a213b604684ed89da1cae609872b972a1cae1f2848986b61222276cb8509db1f9c276c4ed0eed11165c0844590a2111620784458fce1116046844598261caa0a9c44502a71c7c0a949df873a277e2948414938b083c4e2412b873a04aa1c5cb9707170e2c4eec93f0cb1227644e8b7e93b7084c5c6415382a61b7a4eccb9713b32d9c44d49d1970a274636f89d1881e13b22f2c2ad0bcb0acc2f2c5e51711272e5ce89cb8d1a27264d584b2938f2e244e3c287138f2f9414049c5971227165cf89c59386271616189c585761dc24e1c9bf07332e7c1ccc0a9073314941cc49c193b616aa4dfcb89137f0a144dfc199137f06bc379403b807626fe5d9803284a31644128c2510dbd26f610788ac9377083c4ddc20b0d710a0e5c4828381c20a0a494c48112530f04494c9290999220616b8881841e22061c688818ee22206617888093732dfc4dcc9ab0ca526d642c838c93631fdc5c947bd846a09523c2c5e30d3d15e627085798ca615e60e2857887770eec3de4487973a121e24384a28bf32e1c2fcc22b0bf31e142eac5f90b61172e4d78b9688af172c2ea441188ae2e121f4c41107d30fa45c0463f8c7e2e223d4cb7f0f53142c2f945f18c7217c6319845889fb13f45cb41c980be07265c681c984362e0a090c0b50a95017e3ee805f80be04865868121930a2e0a02fcb8300bf017c090419d87da1a7a090c20d1709047e046812080bf26c402fc9b500bf17c402fcb8300bf017c08fc17f023f1ea45be405f8a8a017e3ee805f8fca017e5c1805f9362017e4da805f9372017e23f805f8a3e017e3e8805f8be2017e02f811f972a047e2f1811f80fe047e208811f80e6047e34f811f823e06761e8819d84ca067612a819d846a06765c5819d91ea0676107819d84361dc202fcb8300bf11fc02fc51f00bf0ee402fc54500bf152c02fc8d700bf2e5c02fc41100bf2dbc02fc98700bf188c02fcb9f00bf2e2402fcb7d00bf149402fc7cb00bf05fc02fc05f033b008c0cec74d033b06740e449b9970626e63ee8984936b1f744dacb93136b26d44dccb9713732e0c4dcc48713732dbc4dcc51f13732e7c4dcc4eb13732e244dcc20f1373086c4dcc771136f) (ReplayFast.packedGroup 6 0xddc33ec64f0cfb3c5c33ecb930cfb2e2c33ece850cfb03e433ec65d0cfb025433ec6810cfb0b9433ec6c50cfb17fc33ec79d0cfb180c33ec79f0cfb160433eca270cfb394433ec6190cfb195c33ec2ab0cfb1e6c33ecf0f0cfb274433ecf270cfb289433ecf3f0cfb0a8c33ec6990cfb195433ec9510cfb183433ec5390cfb393433ec6930cfb0b4c33ecf3b0cfb1a1c33ecf230cfb375433ecf090cfb079417a41a59c8206963d281a5887606961b781a585e606966e481a5942606966d581a59b8a06966f281a5869e069646981a59ca606961ac81a58c4a06961bb81a58c9e06965c581a59d0a069607c81a583ae069632e81a5812a069634081a585ca069636281a58bfe06963ce81a48c9b19f469344878d0e0b4a01dc03b16f90b0e12b82c38a1623ea0d4d00b0d69016e3b2805b972e016e161805b96ee016e5c6805b80b606a65b581a9973e06a615d81a9971206a615981a9971606a63d381a9857a06a65b881a9927e06a631081a98c1606a632681a9890e06a626d81a987d206a60d487038c7a1c0e3a78703885e1c0e122870383961c0e1058703970a1c0e1dc8703973a1c0e0c88703859e1c0e2a487038e061f065c987c1916204aa26dc4db0f831f043a1464d970619363b2864d972e1936161864d96ee19365c6864d80b619365b5864d973e193615d864d971219365b8864d973a1936305864d8c9a1f7e50687df83521f7e31e87df885e1f7e3dc87df87721f7e5c982ce8c9b2e7c326cb970c9b24fc326c6210c9b182c326c4db0c9b1f04326c7430c9b26bc326c64d0fbf10bc3efc3b90fbf132425147c185761f065c487c183c61f0226dcb9709b7095c26dc4db0fbf264c3a144879352121e4d784878c9a121e5c98487890e1f7e1dc842e8ecb2e5c3b2c2c30ecb2ddc3b2cb8d0ecb016c3b2cb6b0ecb2e7c3b2c2b30ecb2e2c3b2c8510ecb276c5c244db8576136e5c484db84ae136e285891c85871d94161c05b05871884161c60b0587286c161cb9f05870b0c26dc4db0ef11f060ef844e89b70acc26dcb8b09b70aec26dcb8909b71e9c26dc2c309b72e5c26dc93f09b7188426dc60b09b7136c3e0c1a90f83264c3e0c63d0f81136e15d84db9712136e3ef84db8e5a136e26d88a5914a113a3b2c05b0ecb18843b2c60b0ecb1d944c0cb851303215c4c0c85113032e344c0cb8b13030acc4c0ca1b173d23ee57685628f831f042b147658c161d96310876594361d965cf876580b61d964ed876585861d96425876597161d961598765841e1ae20d2c1a511f50b8e171876492b706944c0436f9ada0dba4a8c9f112a110a64f884288f430b8c4ad46bb834a1aee4f886ba886b27c421a418593e20612013cd6d004f0694013c9f1004d17f60d285fd85c617f66b685fc8aff0b8c2bfcd6d0aff06942bf42a185c60a866b682a08afb0b8c2becd6d0af910e66b6843880cf35b4033436d9ada0db21bec9f106f90b2e6b682ca85cb35b41724685834a1a12308c1a50c211aa64f886a884430b8c110cd6d04410d7e0d2835e8d8327c43d043519ada0d461718350853f0b8c14fcd6d053d193e0d2864e85a70b8c169435986b21b0617186c08d7b0b8c35ec3590d79289e1718e30944b06947764a2193e23dc2014c0291bcd0bce1798db0942700a46f449fd85c638d2469c2e31c711e6e0d28eee8d8b0694779453993e23dca208c9f11ee908461798dae80b72e5c02dc05b04232e74108cb710423228c2a2405b80b60846108854a87bb3c8c1eecf0507b73d045094211972e08461ed821187ba08465c28211952a084604682118c4208463058211842210465cf84118a5210465c5841190a2125a1edc411171908465cb821196d6286a02dc05b0a8905c60b88211830609b20dfcb8d037f212c4c740eb970a03ae42880eb8b3e03ae2d780eb8daa03ae3d1877680b72e5c02dca2100b72dc402dcb6b00b72e7c02dcb7700b714e402dcb8500b7152c02dc52900b72e2c02dc3e500b7149402dc3e900b7186c02dc0cf00b71e6c02dc05b01d70e1c075cb8501d72144075ca9501d72e5c075c93f01d7186c075cb7d01d7033c075cb8301d727f4075c6d501d72e4c075c59101d71ddc075c58f01d70b3c075c0eb037f175c0dfc73f037f1cc40dfc4e7037f23940dfc8d3037f15640dfc211037f01740dfc007037f0f6c0dfc9e10061016e49f805b9712016e275805b8d8a016e28f805b859e016e4d7805b8902016e5c9805b93fa016e0df805b80b628962378a2583762896035828494430fa4510cb97144324fc510c92f0cb114861d185208a732e5c29cc53914432ddc48742cf859e147229cca210a732e2429cc3e90a732e5c29cc93f0a73152c29cc6210a73182c29cc8e90a732e7c29cc72d0a731f7c29cc4db0a73095c29cc1e30a73243c29cc5290a7128861f48a21972e288649f8a218c4228863058a21871628864748a21944228965bb890e94432e7c510c3e914432e5c510c659144326bc362467d9a5219f607c867c943f11dc50fc2e7143f063420d4a0783be281a50dcb97143724fc50dca1b11d128764c981a8892b023424ac3dd0929286e0d48a1b9326226a3efc72d0fbf136c3efc1df04ad166604182f08823186c208cb7d0823170c208c3dd082114e65c58539909614e2168c9a905a326bc168c599172508463ef8211972e)) (q (ReplayFast.packedGroup 6 0x173e00485cf89d6173e48285cf8436173e5c185cf841e173e24f85cf81ee173e10985cf970a173e1f485cf8c2a173e06785cf825a173e04685cf892a173e12885cf8dbe173e54b85c5972e17165c185c58a96171628f85c596ea17162e785c5937a171632c85c58b5e17162cf85c592661e122adcb8b1299113e295844f8c66158a217c2bd085f2e5c217c4db085f24cc217c52b085f19dc217c633085f113c217c42f0ab7281c146436d86da2e5a195c4eb06570cac2adc9d90a3d0f6e27983db84ee0f6e13483db84aa0f6e2b980c287270dec1c9c6b311150e265b3870486db2dbc44d432b972e0cae275832b87260cae28f832b87de0cae5ba881886030844180cdc90603284c180c7a5060310ec180c36f060336ac180cdc506033794180c34f0603234c180ce5306031894180ca01060327f4180ce4f06031864180c37506031a04180c6c506030db4180c43906030d2c180ca270603392c180c60d06030dcc180c2ab06031e6c180cf0f06033c9c180c65506030a8c180ca2506033c2c180cf2306033d04180c69906031044180c35906030ddc180c64f06031e74180c69d06030b4c180c68906030d4c180c3db06030d7c180c95b06033cf4180c693060314e4180c37b06033f5c180c2c506033f54180c6b306032884180c4ff06031844180c57f06033bf4180cefb06030c043ef41f58ab6152a0decf1f142d051e10881479b92051e50981478f4a051e21d814786de051e6d581479b8a051e6f28147869e051e46981479ca6051e31281478b06051e4fe81479c9e051e30c814786ea051e34081478d8a051e04a814785ca051e2ff81478c06051e2c08147944e051e72581478c1a051e1b981478556051e3cd81479e1e051e79381479e16051e79181479e82051e34c81478822051e00d81478872051e16981478d12051e1a9814786be051e4ad81479e7a051e34981478a72051e0ac81479442051e27f81478afe051e6eb814783c23752034cb8900d32e2c034c7a700d3249c034c6e100d3192c3f0400983ea00262408009971a002630d80098c1600260678009972e0026004806980d2051e5c281479302051e5c18147828e06f623e81bd939606f63ec81bd841e0e320a3cb97028f2e4c0a3c9a9028f16d40a3c939028f20640a3c7f7028f06f41954069819e01a630d8069971a01a60fa8069801201a642b8069841e0e32004cb9700131204004cb7d00132dd4004cb9d001311fc004c47d00131274004cb8300132e4c004cb85001326a4004c5b5001324e4004c08900131fdc004c253001322c4004c8b50013083c004c3ab0013051c004c6eb001305f4004c5c500130924004c033001309bc004c069001300243e741f5971a07d602d81f58c3607d65be81f58c4207d630581f5972e07d650e81f58fb207d62e181f590ae07d642581f5970a07d65c581f5839a07d60fa8389945a0e265cf838991360e2650d83898712233e2e588cf9352233e1dd88cf9726233e26688cf85e2233e50f88cf841e233e05788cf8d72233e13688ce945b2e34516ca1d145b212c516cb8b096907d65cb841c839b2e140e6c175039b07340fa4345868a2e5a50eca1d145b083c1c64a1d972e28765c68a1d841e28763b88a1c94570a8c515ca2514573c2c5064a29935e1dda50ecb6f143b2e7c50eca1d14532e2c514c5290a9528765ba8a1d973a287647a851e94372e5c50dc3c91437226c50dca1d0e590d164d487ba83af289c0ebc58103af0d2c0ebcdef03af075c343401593a21ad2008cb7d002310cc008c3450023004400ac015174128361af8a0d9e4a28364ad8a099e82282200dc01b16f9203e5c4880f901e095a504c00112f527c6617877093c31adc35a49699fae25a24d7cc130dbd0b0e1618b88932f11f45ce4981841a2e124bcc69114411f862b187e1848a1f821c1d013070718341c1c65507070a8c1c1ca2507073c141c1cf1f07073cf41c1c979070725ec1c1c383130314e44c0c6b5130310444c0c37b1303402c4c0d00913033f5c4c0c47b13030b144c0c87f13033f544c0c68713031acc4c0c2d3130328844c0c689130313fc4c0c3530c212476504854291f7186447dc61f11f7397447dce4b11f714cc47dca2711f717fc47dc6030b01229678488758cae1aee155879a85ef34a417bc2f71a4d0f6e35d83db86be0f6e47583db9e4a0f6a3efcdd70fbf37543a4c1e50e911f362c08a268f83025417247659a021d963208d028e9f0a8c512474983ba2e8224ec47f093b1f3424e467d831e278210ec64b043b08743a440e99a8603a65c580e98cfa03a60a180e981d204b2381c8750bd10a7e108829f9b920a7e509829f8b0a0a7e469829f9ca60a7e312829f8f4a0a7e21d829f86de0a7e6d5829f9b8a0a7e6f2829f8b060a7e4fe829f9c9e0a7e30c829f86ea0a7e340829f8d8a0a7e6ef829f8b020a7e513829f9c960a7e306829f86e60a7e155829f8f360a7e787829f9e4e0a7e1ac829f86ee0a7e327829f8f3a0a7e5be829f812a0a7e172829f8bfe0a7e3d0829f85460a7e512829f9e160a7e791829f9e820a7e000829f92f60a7e78f829f9e0a0a7e1af829f85ea0a7e4cb829e8cfb084433ecdc90cfb284c33ec5850cfb234c33ec7a50cfb10ec33ec36f0cfb36ac33ecdc50cfb379433ec5830cfb27f433ece550cfb1af433ec6250cfb) (q (ReplayFast.packedGroup 6 0x280c08acfd1022b40cc08ac07f022b095408ac019022b0d4408ac353022b283408ac865022b410c3574045972e01164978045973e01166938045843601161078045893e011607b804587c601161f48045940601167e8804596fa011627580458a3e01162918045875a01165c98045929a01167418045a086011602281158f4e045602981158e8e0456138811580f60456132811582ee04561fb8115882e04561f78115899a04561dd874280a7086c029cb8300a7084c029cb8500a7127c029c20f00a72c44029cacb00a70f2c029c9eb00a71bf4029cc130fcd01161f1804587a201161078045893e011610d8045875a01165c980458746011612a80458032011678b8045973e01162758045842601165c280458e8201161c280458a86011668b80459b7601165c1804581ee01166f7804587ca01167a380458dda01165be80459cba0116022805380a60456138811580f604564e1811587aa045652c84ec80a71e94029c43b00a70dbc029c2f300a70254029c2e500a70be4029cdcb00a7284c029c58500a7234c029cdc500a73794029c58300a727f4029ce5500a7377c029c58100a7289c029ce5100a7189c029c06700a71a1c029c2d300a73934029c61f00a70dd4029c68100a71b14029c65700a70aac029c79b00a73c3c029cf2700a71834029c65500a70a8c029ca2500a73c2c029cf2300a73d04029c69900a71044029c6bd00a70ddc029c64f00a71e74029c42700a7404c029ce4100a71d1c029c68900a72b2c029c35300a72834029c35f00a72194029cf1f00a71804029cf3d00a70b1c029c69300a714e4029c37b00a73f5c029c8f100a73f54029c6b300a72884029c69100a713fc029cf3700a715fc029c58b11c50116275804596fa01161928045896e011612c8045808a014e27080538076014e02e805380a6045601c811585ce03c6183844081cf2e7c2ad4069842201a66e48069942601a62c2806991a601a6729806986b201a6312806986ee01a632780699e2e01a66a1806987a201a61f180698dda01a63d28069887601a61b780699b5601a66e280699bca01a62c1806993fa01a672780698c3201a61ba80698d0201a636280698f3a01a65c9806987ca01a67a38069972e01a650180699fa201a60678069971601a6742806981f201a64b680698cae01a604a8069853201a617d8069855601a6172806984ae01a678680698f3601a62ff80698fae01a679380699e1201a630180698f3e01a679f80699e4601a62c080698d3201a679d8069944e01a620880698d2601a672580698a7201a6306806986f601a64a880698caa01a67eb8069854601a651280699e0a01a678f80699e6e01a63488069944201a635980699faa01a61628069a06601a682186ae80ab2e2402ac7a700ab2e0c02acb8500ab083c02ac61500ab033c02ac08d00ab07cc02ac25100ab2a5c02ac55900ab0f0c02ac5c100ab0874222402b9e1e00ae793802b9e1600ae791802b9e8200ae34e802b93a200ae4bd802b9e5e00ae78f802b805601560738f0480a32e4c028c3a300a31664251404792622762021c04700870024021c60b00871884021c05b0087083c021c49f008703dc021c04300a32e7c028c06900a30af4028c21b00a32e0c028c21300a30f44028c3e900a32e5c028c61500a3033c028c92f00a32e5c028cb9f00a30f24028c74300a32764028c3bb00a3147c028c07f00a31334028c3b900a302b4028c20700a3152c028c0b500a30e44028c76900a30cb4028c47b00a3140c028c40100a314ec028c08d00a325b4197404780b6011e00480478c16011e3108047841e011e24f804781ee011e0218047973e011e03480478572011e15e80478412011e111804787a2011e1f180478c36011e0678047972e011e4978047973e011e1e4804787d2011e5be8047868a011e3a1804793b2011e5c980478776011e3b580478a3e011e03f8047899a011e1dc804784ea011e13b804784aa011e10380478ed2011e256804787b6011e08a8047808e014607680519742014602a805180a203c6181803880d32e5c034c2dd00d30db4497404380b6010e0048043841e010e24f804381ee010e1f48043972e010e0218069971201a603480f181e207d62b681f58ace07d626681f5865607d61dd845481e30b74078cb6f01e321ac4de4069972e01a6497806980b601a60048069841e01a624f806981ee01a61f480698c4201a6305806980d203c616e80f189b603c61dd80f183ea1332034c04300d32e24034c00900d3086c034cb8300d3083c034c49f00d303dc034c21300d32e14034c3e300d30f44034c3e900d32e5c034c61500d3033c034c2d700d303c4034c08d00d31254034c25100d31b7c034ca9700d3081c034c5c500d3156c034c94d00d323d403440f187fe03c65c580f193d203c642f80f18f4e03c65ba80f180fe03c610380f087ff14a41ffc96d07ff13a41ffc3ff0a45010e10780438012010e24f804381ee010e5cb804389d6010e021832b8b960cae4d584a280870024021c21b0087083c021c49f008703dc021c21300872e14021c3e300870f44021c61500871884021c60b0087033c021c5cf00870454021cb9700872414021c2bb008713ac021c51f0087148c021c32b00872dd4021c577008726f4021cb9300871f2c021c3a300870954021c043112d) (ReplayFast.packedGroup 6 0x11616d80458232011608780459a2e011675e8045808a014e1c4805380a603a635880e981ce03a607481cb8426072e5c281cb893e072e07381cb8e62072e39e81cb80a6072e1f481cb972e072e1e481cb868a072e78b81cb9726072e10781cb81ee072e10d81cb8dda072e50181cb9fa2072e49781cb8a3e072e03f81cb88aa072e44d81cb8772072e12a81cb9266072e4a081cb839608765c4821d8f4e087643c844e8397084c0e5cdef0397345c0e5cd270397086c0e5cdbb03972e140e5c74103970e140e5c6b1039740cc0e5d04303971abc0e5c3bb0397083c0e5c49f039703dc0e5c51f03970ee40e5c0e703971cdc0e5c73f03972e0c0e5c2090397088c0e5c3e903972df40e5c54b0397081c0e5c4cd0397072c10ece83043b056410ece5d043b21e410ec273043b09ec10ec769043b030c10ec4ad0ae505663d28159887605661b7815985e6056604a815985ca056617c81599b96056650981598b0a056646981599b8a05666f281598b0605664fe81599caa056635e81599bbe05662c08159944e056672881598c4e05661bb81598c9e056600c815980ce0566343815985a6056672681598c3e05661ba81598d02056636281598f3a056632b8159855605663cd81599e1e056679381598d3a05662668159816a0566809815996fa056630681598caa05661518159944a056678581599e4605667a081598d32056620881598d82056610e8159924a056611d8159802e05661a88159807605661a9815982ee05661af81599c8205664ad81598afe056679e815989fe056634981599442056629c8158843b2df410ec007043b09c410ec6b7043b238c10ece41043b0a7c35a41cb8776072e26681cb8a3e072e1dc81cb970a072e39881cb8e7a072e39b81cb905a072e41d81cb847e072e3b481cb88f6072e23081cb8802072e00381cb9202072e49281cb8e4a072e00b81cb84ae072e06181cb8c82072e27081cb851a17a2074cb8b01d30fa4074cb9701d30f24074c34501d33c5c074cb9301d340cc074c0f701d337bc074cb8501d30f94074cf4701d30f44074c3e301d31bb4074ca0301d33f44074d01301d3350c074cb7d01d324bc074c51f01d301fc074c45501d3226c074c25501d30eec074c01901d3410c074c6af01d306f4074c24701d308fc074ca0501d32e24074ce5b01d31ad4074c53301d303a40e5cf31039724040e5c8ff0b2106f63d281bd887606f61b781bd85e606f669381bd812a06f617281bd85f206f66e581bd942606f62c281bd91a606f66e281bd9bca06f62c181bd93fa06f672a81bd8d7a06f674281bd8cfe06f632781bd80ce06f630181bd8b0206f651381bd9ca206f631381bd8cba06f634081bd8d8a06f63ce81bd971606f680981bd854a06f615481bd8e8a06f639d81bd83ca06f60f081bd899a06f617a81bd905206f678681bd800e06f613881bd9e4e06f635b81bd91c606f672081bd8d3a06f635a81bd887206f672581bd91f606f616981bd8cae06f629b81bd855606f632a81158f36045615181159e12045651281159e46045678281159e8206f2073cb8501cf083c073c9af103d014e1f48053841e014e24f805381ee014e5cb8053925e014e28f805388aa014e2b2805387761332022c009008b010c022c2db008b3af4022c10f008b0464022c2d5008b050c022c05b008b1854022cd43008b1884022c60b008b186c022c0cf008b039c022c213008b37bc022c3d1008b0f8c022c6ed008b345c022c7a5008b10ec022c36f008b0bcc022cd27008b0254022c2e5008b0be4022cdcb008b284c022c585008b234c022c21b008b36ec022cdc5008b3794022c583008b27f4022ce55008b1af4022cb85008b1d04022cddf008b1604022ca27008b3944022c627008b0ddc022c64f008b0e14022c543008b2e7c022cb83008b083c022c49f008b03dc022c209008b088c022c3e5008b3d1c022cfd1008b2e5c022cb7d008b0114029cb8900a7396c029c53300a71e9c029c61900a717fc029c37500a71a1c029c68100a70b4c029c6c500a73934029c60d00a70dcc029c2ab00a71e6c029cf0f00a71e54029c94d00a73a0c029c65500a70a8c029ca2500a73c2c029cf2900a70454029c3ad00a7014c0e5cb9303973c5c0e5c747039709c40e5d0430397072c10ec353043b0d440fac01b03eb0d5400841cb9e46072e7a081cb8d32072e20881cb9712072e21381cb9406072e80981cb941a072e1af81cb90ca072e4ad81cb8c02072e79e81cb858e072e34981cb8a72072e1bd81cb9fae072e47881cb9faa072e35981cb9442072e34881cb89fe072e79b81cb8c22072e79881cb9e5e072e40d81cb8fae072e77e81cb91de072e12b81cb8a16072e40781cb8a1a072e0e581f588be07d643b85e8822b084c08acdef022b1bb408acd17022b1e9408ac43b022b0dbc08ac2f3022b025408ac2e5022b0be408acdcb022b284c08ac585022b234c08ac21b022b36ec08acdc5022b379408ac583022b27f408ace55022b377c08ac581022b289c08ace51022b189c08ace5b022b186408ac375022b1a0408ac6c5022b2e0c08acb89022b14cc08ac5ff022b1a1c08ac2d3022b393408ac60d022b0dcc08ac2ab022b1e6c08acf0f022b195408ac2a3022b289408acf0b022b3ca408ac6bd022b0ddc08ac64f022b1e5408acb97022b)))) (q (q (ReplayFast.packedGroup 6 0xf8c018c6ed00632e0c018c02100632e74018c49f00632144018c0e700631cfc018c73700630f04018c8d50063345c018c60b00631884018c04500632e7c018d03100630e14018c54300632e5c018c9ab0063410c018c6af00632194018c20f00630eb4018cb930063186c018cb7d0063236c018c3cb00633c5c018c2090063088c018c3e90063280c018cfd10063033c018c0a10063050c018c2db00630464018c10f00633af4018cd270063152c018c5250063051c018cb890063396c018c53300631564018c6fd00630564018c29f00632b2c018c5fb006300c40dec401037b39040dec6ef037b24340dec177037b0ee40dec743037b0fbc1fb4147973a051e1d681479726051e30d814796fa051e39f81479706051e39b81478782051e46d81479e2e051e6dd8147837a051e40a8146837b345c0decb9d037b1cfc0dec737037b0f040dec741037b18540decd43037b186c0dec0cf037b39740dec159037b06bc0dec23b037b0a7c0dece41037b1f940dec6ef037b0ee40dec245037b0a140dec3df037b0934018415996fa0566003815988e605660c7815991c60566720829e828f15640a3cacb0ddd02865c180a1970a02865ce80a185ba02865ba80a190420286411844480d30084034cb9d00d3182c034c62100d32e2c034c04500d32e7c034c5290a9501565b7831280a702847974047970a011e4288054804300842a24045972e01164d589d88087289c021c6751449008631080218c1600865cb802180b600860048021870a008680980218c2a00866a180218c360086067802187d200861e8802187c600861f280218dda00867a38021808600863ed80218fa600863e380219c82008610780218426008610d802184460086104802181ee00865c280219bde00865c180219b76008642b802190a2008682180219d7a00865c5802181f2008602380218286008616a80218232008608780219a2e00860298021879200861c48021868a008681980219e2e008603480218d620086357802180420116022892e80430fa4010cb9700430f24010c34500433c5c010cb9300433a14010cb8b00431bb4010ca0300433f44010cb7d004303a4010c25500430064010c23f00430a94010c52f004324bc010c51f00431154010c89b00430eec010c4cd004306f4010cdd70043051c010ce5d004309ec010c0c300430034010c0170043004c010c7f900432e84010c4cf00430b9c010c06d0043008418b4147812a051e17281478f6e051e21d814786de051e17c81479b8a051e17981479b92051e6f281478b06051e4fe81479c9e051e47d81478cae051e15581478f36051e00c814780ce051e30181478b02051e51381479c96051e343814785a6051e29b81478caa051e1518147944a051e7858147899a051e50981478b0a051e46981479ca6051e31381478cba051e34081478d8a051e78781479e4e051e1ac81478cfe051e32781478f2a051e80981478d12051e1a98147941a051e35a8147a016051e25681479546051e180814782b2051e0fb88e281d313cc074c3a3094501a65c5894c80a72e2c029cb9f1299011e30580478c42011e004804780a6011e15e80478086011e3e3804780b6011e1098047970a011e42880479716011e15680478566011e5cf80478586011e3eb8047972e011e1e480478436011e5c180479712011e2998047870a011e35880479cb6011e15880479d0a011e42b80479d7a011e82180479b76011e6f780478412011e11180478fb6011e720804787ca011e7a3804787a2011e1f180478dda011e1f480479406011e7e88047a026011e30a80479a86011e30d8047808e01a61a28069a06601a6357806981d201a668b806881d303e4074c7b701d310ec074c36f01d30bcc074cdc901d3284c074c58501d3234c074ce5301d31894074c65d01d31a04074c6c501d336ac074cdc501d33794074c58301d327f4074ce4f01d31864074c65701d30aac074c79b01d33c3c074cf1701d33c9c074cf3f01d31a64074cb9301d30d64074c67f01d3193c074c79501d31e7c074cb7d01d301e4074c2f501d33c24074cf2301d33cec074c69301d314e4074c95101d31ad4074d00b01d34024074c4ad01d30044074cd170601014e02180538012014e1098053970a014e42b82dc808b2e5c022ca03008b3a14022c359008b36ec022cb8b008b03e4022c7b7008b10ec022c36f008b0bcc022cdc9008b284c022c585008b234c022ce53008b19fc022c64f008b396c022c625008b1974022c681008b1b14022c79d008b0254022c2e5008b2e0c022cb89008b14cc022cdab008b3714022cde5008b160c022c9fd008b393c022c8fb008b195c022c2ab008b1e6c022cf0f008b3c9c022c69d008b17fc022c603008b1604022ca27008b392c022c60d008b1954022c2a3008b2894022cf0b008b3c8c022cf41008b1a64022c411008b1b04022cfd1008b1154022c89b008b24cc022c941008b051c022ca05008b1ad4022c983008b10d4022cdd7008b3754022c81b008b1f5c022c735008b14ac022c8850585010e1f280439e8e010e1e8804387c6010e1f480438c42010e3058043972e010e02d80438012010e1c280438c2a010e6a180438c36010e0678043841e010e1098043893e010e10d80438446010e10480439706010e6dd8043808601160a1804585aa) (ReplayFast.packedGroup 6 0xc1f745cb970e172e0c48424813b2dfc045c5b50117022c04e45c58bd62dfa1bec48106fb29b41bec4cd06fb04a45c9414d829a1b42142c481050b2c4428f41b5836a0a121bcc37d06f1170635486ac8b071b04356437f86fe28821a7ca13069d00a601485828b0b284c2c142f385e6372a17cc2f31b9108461088dc885970b2c17c42e585ca0be229cc2cb0bfd0e061c08538857f0afc362434f869e234a2c1c58511a50d361a689fc86df160c4fe436786ce0dba2ccc9771709161e4de82dc8b03084c5c2442b88562e7a028c051173915ee4af8b828aef17545c341538e3a054a2b9cb75130d13fe27f8b7e8adb16b45c3444596de111221ac43516fd159e4d58b7e8a37146c5ce40e981d22e722b2c21b1719011e4268046848f091c5c245618dce2e1a2adc9b5171914ee4818b8c8a57086c5c6451380b2236a281c3bb12a509ee13d8b88859f0b3c5ce44b184362e321eec18f08e50e661f4854485571744145423b972608ee78b823b85f60f720c2ce4b030b37141cc40a79326029e4cf825680870d64021c02900871614021c8d30087394c021c67f0087193c021c2f300873724021cde30087160c021c9fd0087393c021c62700871974021c68100871b14021c6190087195c021c2ab00871e6c021cf0f00871e54021cf2700870004021c0a700870bfc021c23b00873c24021cdab00873c8c021cdc500873d04021ca170087377c021cf1f00871604021c0431e09014e3eb84b080570614015c053005513fe4d5865289db2dfc276c4b909db194c276c99f0a15109e22f86ec88233c9c208c9091e2d0d2e1a58a2685873cec161c693058714e4161cf3f05871a64161c4110587109c161d0130585136e56d888c86871adc1a1c26f06870d0c35a44cf8d321042263c6810d8912c61c78846894726ec251cc2b1359125678584959e0a125678684959e52125679184879e3e28220eece8503bb2e2c0eeca0b03bb0dbc0eec2f303bb37240eeca1303bb16140eec8d303bb1af40eec78d03bb193c0eecf1703bb36ac0eecdc503bb37940eec58303bb27f40eece5503bb18940eec65d03bb1a040eec6c503bb1e740eece4f03bb18640eec65703bb0aac0eec79b03bb3c3c0eecf2703bb00040eec0f903bb02540eecb9303bb2e5c0eec8c503bb3f440eec2e503bb260c0eec5ff03bb375c0eec1dd1ba90a366f7828d970a0a36171828d8f420a3607c828c802b3c3c00acf27002b000400ac4b1002b1ad400acf0b002b0054243cf23090f09b4243cf41090f0bfc50a447b9f8211ee7e1847b93f611ee4fa8ba288bf0a5c227cd01089f340c227c765089f18c412b444590d622b20aec9f702bb27cc0aecba302bb056c0ae444181521a1a048cd17012105666f78159970a05665c5815982b211064268ebc88772e7c21dcb2d085d10d631985f2885f2e7c217c8790a2510a65c384298daa1b4a1ffc11500031a74000c00107ff131c79f43db8b561aaa1eac08d09ad0e666ef87cc871f18ec3164389939a0e264e9825686db037c27042fd973a0bf64cc82fc86c30fa41b043438b162742151c2a30f05087604a821c865f2e1c197c1890849091634382459e160912196c18d08e50c960b5872686470d0c44442c5971a0b161c782a398561ae20acce8302b308440accdc902b3284c0accb8b02b31d040accde302b30d3c0acc8d302b3394c0acc62502b319740acc68102b31b140acc15905470dbc151cdab05473714151cddf05470d34151c9fd0547393c151c6190547195c151c2ab05471e6c151cf0f05473c9c151c35905471e34151c64f05471e74151cb9705472314151cfd105470b8c151c2a3058b2894162cf0b058b2834162cf23058b0d4c162cf41058b1a24162c001058b285c162c2d3058b3c7c162c687058b3c14162c5ff058b0bec162c2c505c90c4e60f876e83cb264c44741dd83ba07960f2831385ea0452181c53104a90b1e21d836e82b31e940ac42c388520b0e79b82c390ca0b0e34882c38d5e0b0e51082c38f0e0b0e2a182c387fa0b0e82282c3918a0b0a122c24514190b1617b809485871acc161c9690af50a363e085fe848b09141a941d58a5e075208ac603022b160408aca27022b392c08ac60d022b0dcc08ac7a1022b0aac08a41e183c209b213dc27f04f72f8c1404277880a09de0018a028487090c4b3421d85ca087212cc04b04a902960528398849b08bc4e34247811207320e5c1cb06a509161698688843b0d4c10ec5ff0397121c34441bd86de056621d815986ce05666a181598ce60252010c0211709051e349853881530b942ff40a19cba02864098e5a80d31944447405b8ac2016e2da85f6808f1e3c02a4031971a00c65b7898880130024018cb9500630f942a2401f803e2e5200acf49002b2e5400ac0a9002b0c8c00ac4b100290026004854480430f7c2c340098c1600263108009804200265ce8009808a00265cf800980d200265cb80099356002600480318c2a00c6067803187d200c61078031842600c624f8031843600c65c28031970600c6428803181ce00c639f80318e6e00c639e80318e6200c61e0803191aa00c62d780318062011e16a80478576011e5c48047808e016e217812c8063016c018c0090063084c018cdef006301a4018cb8500631d04018c21b006336ec018c6150063350c018c3d10063)) (q (ReplayFast.packedGroup 6 0x2e0c00fc01f04432dfc110cb87044326ac110c5eb0443080c110cb9f04432e2c110c2a104430884140c54500df0074037c00b00df2984037ca5900df0f7c037ca6d00df2e4c037ca6700df1204037c3e900df0f94037c37d00df2e54037c5f900df207c037c0b500df213403742218a8a08868188221806208865c1822196fe08865c58221854208860058221803e088652c822184060886530822190fe0886536822194ce08865c38221935608862f58221973e08866dd8221870a0886721822187d208861f2822187a208861f1822186fa08865ca82219e8e08867e882218dda08862548221842608861118221816a08866f782219a86088682182218992088614082219712088672d82218a6608864ae82219d7a088600e82219a2e08860c08221811a08862ef8221844204b2140c42505031884140c17d050321342cc401f973e007e00f82818a52152a00fc031003f2e0c00fcb7f003f080c00fc349003f2df400fcb87003f26ac00fc5eb003f2e7c00fcb8b003f0a8400fc00b003f0a0400fc499003f007400fc425003f16ec00fc3ad003f1b8c00fc181003f03dc00fc18f003f105c00fcb93003f0d8400fc129003f133400fc493003d0a062a2828180620a065bf828193560a065cf828184060a065c5828185020b0e5c182c38ec20b0e1dc82c3970e0b0e1cc82c385420b0e00582c386920b0e5be82c38bd60b0e1f282c391460b0e1db82c3972a0b0e32c82c397260b0e1dd82c392660b0e19582c38c420b0e5c482c39cb60b0e161831383de0c4e36c83138af60c4e3798313888e0c4e0c083138a960c4e1038313900e0c4e3fe8313811a0c4e2f18313825a0c4e2aa83138626277a161c03105872e0c161cb7f058726ac161c43d058714cc161cebd0587080c161c34905870edc161cfd105870f8c161c3d105871bb4161c3e505873d1c161cb950587228c161cdef058740c4161cb9f058736ec161c385058717ec161c58b0587410c161c4c90587345c0e5cf1703973a0c0e5ce4303970d640e5cb8b03971d040e5c0290397394c0e5c67f0397193c0e5c625039719740e5c4c703971e740e5c2110397378c0e5c36f0397393c0e5c6190397195c0e5c6bb03973c3c0e5cf27039700040e5c38503971e940e5c1bd039736ac0e5cdc503970b8c0e5c74f03973c2c0e5c9d103973c8c0e5c565039710140e5c2c303970bdc0e5c01903973c7c0e5c5390397072c1af432b970e0cae1ee832b80620cae5c1832b96fe0cae4d5832b8bd60cae101832b973e0cae4ae832b909a0cae5c4832b8faa0cae212832b814a0cae0bb832b86560a8e13682a388d61332150c2a317190a061a4828189322df2037cb8700df0c24037c01d00df0604037c08d00df1514037c54b00df0f44037c3e300df0a04037c06f0543031c150c7c50aed088678b8221842208862c282219ca608861ac82218c4a08861bb82218c9e08866f1822186de088672782218c3208861ba8221898e08863ce82219d06088632b82218d76088678782219e4e08860008221972608863d28221858e08866d582219b8a088617182218e9e088678582218056088679182218aca08867e082219f86088620282219e82088617b8221880e088600c822181da08862678221854208862bf822184420de617a837992b60de63d683798bfa0de679e837987020de64bc837986f20ff62e083fd87fa3f62005cb870017002c2a24203970a080e1098203973e080e5c682038546080e25a8b8a816b080c5c240439cba010e5c480439e2e010e5c980438986010e05a804384da010e0588043815e010e021862d84fe18b6178862d86ce18b6040862d85ee0242101c8550407178c101462192062e3200fc501003d17e65c385f9884a17e6197891884df2e24137c7b504dd15960378565880a08ea0c0c1811709155633b85558cf617a20bccb8502f321340bcc8ad02f31ddc0bcc8630f4500c610d80318aaa00c65c5803182f200c62fc8031806215965cf85658a52152a018cb8d006300c42b2c86b0ac917e61068b848acb308435c455582f215562b28555843615522b2c20d170915565c68555909a263a251c3a30a450a062aa82818a4e053a0ccc0e1050106062c88181983e1dd20bcc56502f32e240bccb8702f3152c0bcc4a302f32e2c0bcc53102f314bc0bcc87302f305e40c0c18103332e140ccc1990bf3137c2fcc5ff0bf30ab42fccc210ef106665c48199833217e65c385f9845617e604285f88947128c310c84d1309128e2518b848c3b21345c2420384062e12210c3d10841186e1dd84548997132c26b460b8f1e0e322e8c35f12b5168e11689c684071644101c7730407080c1ef44c9923a2e7a260c4c90a3d007e2d2801f8b6a007e5be801f803e2e4a038cb8700e301c4260c22f0aed03ee3db80fb8f4a03ee69480fb9a4e03ee07d821886572e1c195c41706571304195c8bb06570cac2e2450d8e9e143674186548a132dfc284c5a50a131424286c61d09d914265bf85098b4a14262e8850c8557168c15540f581ea1422290c52117391826240860994ce1daa300c9c9173917fe1568a188bf72e0c2fdc3c3118117de44285f7910617a221ecb9d087b296448f437f92f20dfe21e837e8af31ca42bcc9e50af32dfc2bcc5a50af117561dd86588ba3182427645cf8f7e1e22201c4030b9f) (q (ReplayFast.packedGroup 6 0xa04027c2131709002e5bf800b970e002e018800b9706002e4d5800b8bd6002e005804f9716013e027806f84d2152a027cb87009f2dfc027c031009f2e0c027c9ab009f17ac027c00b009f2e2c027c25f009f2e24027c203009f0e5c027c04f00df2c1c037ca6d00df2e4c037ca6100df1204037c01f00df21ac037c2d900df1514037c94d00df081c037c1fd00df05e4037c4610a21002e101800b96fe002e5c3800b8062002e5c1800b9356002e2f5800b8502002e2dd800b8546002e00e800b809e002e583800b94da002e5c9800b94c2002e52c800b8902002e005806f803e01be023806f87be01be109806f85ba01be3ba806f857a01be2a2806f8bb601be103806f80de099e0bc826796fa099e288826787ba0baa101c03104072e0c101c04f04072984101ca6704072dfc101cb87040726ac101c5eb0407007c101c20304cf0e64133c37d04cf099c13bc54b04d30e5c134c28f05b9099e12f82679712099e56f8267970e099e4358267929a099e1038267872e099e288826795460b6212fc25f170d080e81882038062080e5c18203809e080e53682039e2e080e5c9820394ce080e809820394c2080e52c82038902080e15182038502080e5bf8203970e080e4d582038bd6080e00f82039716080e02382038426080e13382039712080e43c82038732080e1be8203840609a62ae854a84cf2e2c133c00b04cf2e1c133c38504cf390c133c42504cf1884133c17d04cf0e5c133c2dd04cf1ac4133c18104cf1f9c133c06104cf09ac133c54504cf099c134c5db04d32154134d04304d30f8c134cd0104d32df4134cd4304d31abc134c3dd04d32184134c2770d69013e151804f96fe013e5c3804f8062013e5c1804f9356013e2f5804f8692013e5be804f857e013e00e804f884a013e1cb804f8b76013e1d6804f81ee013e0c7804f9726013e134804f9716013e115804f9712013e2a2804f8a96013e103804f82f2013e147804f809e0c22134c03104d32e0c134cb7f04d32e1c134c2a304d30a04134c2bf04d30074134c6e304d316bc134c3ad04d32e4c134c6f304d303dc134c9ab04d317ac134c39704d3007c134c34904d32df4134c49904d3002c134c04704d30604134c2dd04d30234134c36104d31514134c3e504d30f44134c3e304d32e54134c72904d31964134c93304d3178c134c5cd04d327dc134c12d04d31214134c04904d32e24134c25504d309a425142bf970e0afe5bf82bf93560afe01882bf97060afe00f82bf85020afe15182bf86920afe5be82bf89320afe00582bf8bd60afe18782bf89660afe3b082bf97120afe1cc82bf884a0afe0be82bf92ea0afe1cb82bf84620afe37182bf84560afe2cf82bf8b5e0afe5c582bf808e0afe0c082bf85ba0afe46b82bf840e0afe04682bf857a0afe5ca82bf8e520afe32c82bf92660afe2f182bf8b9a0afe4fb82bf96920afe48082bf8f460afe09682bf8bd20afe38d82bf8ede0afe18c82bf8cf20afe56483c885470a04151c21317090a065bf8281970e0a06018828197060a064d582818bd60a0600f8281971a0a0635c828189f60e5a13bcdbb04ef2e0c13bcb8904ef397413bc8cb04ef345c0ac42218dae08862ef818084072e24101cadf04072984101ca59040709bc101caa30875007e5cf801f803e080e4a68b8a803f00c400fcb7f003f2e7c00fc203003f088400fc01f04ef26ac13bc545005f2e0c017ca6d005f2e4c017c481005f2e1c017c5eb005f0fa4017c3e5005f05e4017c659005f2e54017c213005f0074017c425005f0e5c017c061005f105c017c3dd005f2df4017c5df005f0604017c097005f242c017c02f0781088615082218aae152a00fc01f044300c4110cb8304432dfc110c20304430d24110cb7d04432e1c110c9ab044317ac110cb9f04430074110c425044316ec110c3ad044303dc110c18f04432e4c110c417044315140bcc3e902f3228c0bcc1290999007e5cf801f803e05e6294854a803f151400fcb87003f00c400fcb83003f2dfc00fc9ab003f12cc00fc399003f007c0bccb8b02f30b140bcc72902f319640bcc16702f30eec0bccfd102f3080c0bcc74102f33a0c0bcc76102f340c40bccd1702f30d240bccb7d02f317ac0bccb9f02f336ec0bcc38502f3390c0bcc35902f30f940bcc3d102f3228c0bcc3e302f304740bcc3b702f3043c0bccb9502f33d1c0bcc6ed02f3350c0bccb9302f33c5c0bccd2702f325040bcc7a502f30b1c0bcc3dd02f302540bcc2f902f30b940bccde302f337140bcc34f02f3377c0bcce5302f30d340bcc67f02f3393c0bcc62702f319740bcc68502f3084c0bccdef02f31f340bcce4b02f3187c0bcc65702f30afc0bcc79d02f30a040bcc01d02f31b8c0bcc6f302f320840bcc18102f3167c0bcc90102f305e4110cf3104433af4110c6bb0443410c110c54b0443081c110c4c904431494110c22104ef2b2413bc27705472744151c74f05470b8c151ce5d0547205472d4221971608861ef82219e6208865c9822196fa08865c3822184420a8e21282a38e360a8e0bb82a389560a8a140cb9f05030e14140ca970503025c140c8ff0503410c140cf3105031324110cb830443238c110cfd1044336ec110c2db04433af4110c01d0443072c110c6f304430f0c72e401f973e007e00f82218a52152a00fc031003f) (ReplayFast.packedGroup 6 0xbe3c9802f803a00be3b5802f8b9e00be249802f80fe00be038802f872e00be049802f96fe00be037802f971200be051802f972600be1d4802f809200be12a802f805e02e62e780b9892610c2017c005005f2e24017c04f005f1e4c017c493005f2e2c017c181005f0234017c509005f2df4017c0b9005f178c01740b98f2602e60c080b9811a02e65ca80b985c2132a051c5b5014729a4371404996fe012611a80498092028e5c580a38302028e04680a3824a028e42a80a38d36028e34b80a38eee028e44880a38be6028e39885f080df2e1c037c00b00df2e74037c76b00df02bc037cb7f00df024c037c5bb00df0e5c037c42500df013c037c06100df1e4c037c01d00df173c037c49300df01fc037c51f00df08bc037c4f100df08ac037cb8b00df0604037c0b900df0954037c0a300df2df4037c18f00df01bc13640a3811a028e11080a38bb2028e5ca80a3824a028e05183b28173023405cc5cf01730ea405cc07501732e4c05cc5b50173252405cca69017313f405cc2530173244c265408b96fe022e12a808b8752022e0458b92815f2e1c057c00b015f1dac057c5cf015f0184057cb85015f1714049c20f0127002c049c42501270e5c049c49901272df4049c76b012701fc049c06101272dfc049c5a50127173c049c49301272e1c049c00b01272e74049c48f012716dc049ca6901272e4c049c3a9012702e4049c93f01272e54049c093015f0494057c54f015f012420c4071801601c65ce807188fe01c60308071970e01c60058071875e01c62e2807180c201c60e0842480c3083c030406f8a5a1522030cb8300c312c4030cb8700c301c4030c0d100c3002c030cb9d00c32e0c030c47f00c301fc030c0c700c3147c030c06f00c32e14030c21b00c30954030c3d100c30184057cb8b015f14c42a44071970e01c65c18071801601c65ce8071872e01c623f80718a3e01c60378071970a01c603f8071896201c62a2807187c601c610d807180c201c65c5807187a21ef2037c20d17050186426806191ea0ca2027c8d7009f2a545ca400b841e002a023c3e90a89010e1f4854480630044018c22f006313c4018c25500630ea4291402f87a200be2a4802f8146049200fc501003f0f8c00fc5e3003f023400fc501003f04b400fc3d1035500461d184ee801700c4005cb8300172dfc005c9ab001736ec005cb8700170e14005ce430017007c005c8c5001717ac005c2810017002c008c1490023050c008cd1700233f44008c04f00230044017c0f9005f097c017cb89005f396c017c535005f14cc017c02f00871204021ca590087299c021ca61008729b4021d013008721fc021cb9300873c5c021d04300871514021c94d0087152c021c96f00870fa4021c3e300870474021c17900871ac4021c52f008715e4021c1290087350c021c20900870b6c021c21300872df4021cebd008737bc021c3970087096c021c3dd00872184021c29f008708d4021c26d00871ad4021c255008702bc021c6af00870bc4021c3a3206100be00f802f970e00be5bf802f806200be5c1802f935600be2f5802f802200be12f802f971200be56f802f809e00be1a4802f861600be594802f96fa00be1cc802f923600be12d802f803a00be212802f872e00be2da802f81ee00be0c7802f846a00be5c9802f8a8a00be2a5802f92de00be1f1802f82f200be414814e8023013c008c28100232dfc008cb87002300c4008cb83002326ac008c5eb0023007c008cb8b002301bc008c481002329b4008cb9300230044017c5bb005f1514017c54b005f081c017c31d005f0f44017c3e3005f00bc021c179008715e4021cb7d00870f740384011806200465c1801180de00465368011972600465c58011809e00465338011a02600462408011803e00465bf8011808e004675e80118e82004674180118502004600580119a2e00460a18011829200465c38011935600462f580119b7600461c280119c8600468188011884a00461cb801180c2004682180118a8a00462a58011840e00461f4801187a200461f18011805e00460bc80118af2004637680118d620046104801185aa0046109801196fa00463d280118d5e00466f7801187ba004643080118d6a00461aa80119052004617580118022010e217804280df2e2c037c04f00df2dfc037cb8700df00c4037cb8300df26ac037c5eb00df007c037c34900df2df4037c06f02b300740acc42502b316ec0acc3ad02b303dc0acc18f02b32e4c0acc54502b3152c0acc20702b30f440acc3e302b305e40acc55d00e320a4038c2eb00e3148c038c42f00e30e8c038cb8900e301c412a406f970e01be5bf806f935601be018806f970601be00f806f809e01be1a4806f96fa01be24c806f971601be68b806f8bd601be6dd806f870a01be721806fa06201be187806f896601be3b0806f971201be72e806f873201be48d806f884a01be118806f84ba01be394806f8b3e01be2d7806f8b6a01be0be806f92ea01be0c7806f93e601be5a6806f93ee01be5a7806f968e01be5c9806f9e2e01be422806f8f4601be358806f8ede01be3aa806fa08601be2a2806f91ae01be357806f8d1e01be1e8806f914601be1f1806f972a01be6a1806fa02601be376806f8d6a01be0ac806f9b4201be465806f834e01be54b806f974601be2e68180809f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e65c580b991ae02e62a580b9972a02e629280b9812609b2048c30701230c3401c4031970e00c60ac8031970600c60a58031971a00c61098031970a00c600e8031803e00c61078031801600c62a58031884200c62928031812200c68188031962e00c623e80318de600c65bf8031891a00c65be8031819600c61ee803191c200c60bb8031872e00c6221803184da00c620b803189ce00c601880b98a4602e65c480b9860a1bfa048c14b01232e34048c21301232e14048c00b01232534048cb8b01231d04048cfd101233a0c048cb870123152c048c5250123235c048cf4701232e54048c54501230f8c048c4210123410c048cb6701232dc4048c15901232e0c048c01d012337bc048c22301230824048cebd0123007c048c20f012336ec048c3850123390c048c4c901232dfc048c6ed01230eb4048cf17012305bc048c5330123024c048c06f01232df4048c0cb01232384048c17701230e5c048c26d01230a74048c2ff0123024405cc3090173345c05cc1430173043c05cc11d017302e4068cd2701a3350c068c02701a31014068c22f01a3396c068c0d1024b072c092cb01024b298409240919d0602461ac8091971602463a080918052024672980918cfe024632780918f2e024610880919bc602461b780919c9e024631380918cba024626380919e1a02467938091800202461608091857602462af80918172024672d80919f8202461b880918c32024632b80918d76024678480919e4602467a0809192f6024678f80919e0a02463a7809185c602466e280919b560246163809186ce02466a180918ce602420b7cf1702df3af40b7ce8302df390c0b7c35902df2e2c0b7c74102df00a40b7ce5302df19fc0b7c64f02df0f8c0b7cb8702df2e240b7ce5d02df14ec0b7c62502df045c0b7c10f02df04740b7c65d02df345c0b7c39702df349c0b7cd4302df131c0b7c7a502df08bc0b7c09502df0b1c0b7c2e502df1e740b7c25502df0be40b7cdc502df0bec0b7cde302df0b8c0b7cf0d02df0dbc0b7c74f02df3c9c0b7ce4f02df00040b7c61902df22942b2414b803e052e107814b82b2052e5c1814b970e052e005814b96ea052e2a2814b91ae052e2a5814b8842052e5ce814b859e052e1f1814b972a052e294814b8a4a052e273814b89d6052e274814b9716052e5c4814b8aee052e12a814b818e052e11c814b96fe052e206814b8356052e136814b82fa052e1098092803f083c00fc179003f2e7400fcb93003f056400fcb83003f2e1c00fc01f02972e340a5c21302972e140a5c01d0297235c0a5c54b029725340a5cb95029714940a5cb8b02972dfc0a5c5a7029710340a5c5bb02971f3c0a5c51f0297139c0a5c4eb029709b40a5c16f1711007e107801f82f2007e5ce801f9726007e0ac801f9706007e5c3801f8016007e46b801f8a96007e5ca801f8a52007e292801f9716007e0e0801f881a007e1cb801f8b76007e0d5801f82fa007e3e7801f913e007e16d801f8426007e03f801f8ae6007e46c801f970a007e5c4801f8dfa007e00f814a83830c545bf41ab973a06ae2dd81ab8f9e06ae28f81ab89ce06ae47a81ab84da06ae19781ab8c3a1dc20bccb9302f305640bcc00b02f31a340bccb8502f32e0c0bcc01d02f30eb45bf416f831e05be0378b7c82b32e1c0acc54b02b314940acc54502b30f8c0acc42102b3002c0acc21b02b32f740accb8d02b32dd40accb9d02b301fc0acc25502b3147c0acc0c702b3139c0acc16f084904965c481259706049679881259e5e049640d81258b16049647781258786049613781258dca049643b870281a33c5c068cdef01a32e14068c74101a300a4068ce5301a30d64068cdbb01a31e94068c1bd01a30be4068cde301a30dbc068ce4f01a3189c068c37701a3193c068cb8301a314cc068cdab01a33714068cddf01a31f34068ce4b01a3187c068c37501a3131c068c79d01a31834068c37301a31aec068cf0f01a33c9c068c00101a31b8c068c44701a31bcc068c59f01a316bc068c0af01a30604068c5e301a31734068cd4301a311ec068c28d01a30a7c068c74f01a30bdc068cf0b0ac902e600d80b987ae07d2057ca8f015f2a5c1e140719bae01c66ea807183ce0782030c5b500c30184038c6d900e31b2c038c3c300e31b3c4ac40618dc601862c786ce805f173c2ea400b8a8a002e005802f973a00be017806188fa01865c98061876e01864d48b7e809308bc4d0402f80c200be5c3802f801600be3b5802f8b9e00be2e2802f8a8a00be5c3802f801600be2dd802f872e00be030802f809200be5c2802f803a00be01780718ed601c62e7807180fe01c628f807180e202be1f480af87ca02be1e880af87c602be1db80af8baa02be5ca80af84aa02be5c980af846a02be11780af971602be5c480af96fe02be10780af812602be26680af9052152a037cb8500df16cc037c5a500df0884037c1ff00dd024e5c28093970e024e003809387ba024e5be80938b4a024e110806f8dca01be04b83c280932e1c024c00b00931dac024c5cf00930184024c5c500931514024c00b0093172c024c5bb009300bc024c76b0093173c024c51f00930fa4024c5d500931334024c8290a9500be5c3802f801600be3b5802f8b9e00be030802f8b8a00be5c3802f801600be5ce802f815e00be027802f80c2) (ReplayFast.packedGroup 6 0x2e2404bcb75012f16bc04bc9ab012f17cc04bc0bf012f151404bc21b012f011c04bc3d1012f0f8c04bc819012f196404bc0e1012f04fc04bc933012f084c04bc20f012f0b5c04bcb85012f215c04bc8ad012f09a404bc7c3012f1e8c04bc3a1012f2e8c04bcb8b012f025c078ca9701e31ce4078c4e501e30f04058c945050d022e42b860a80cb002c032cb7f00cb2e5c032c00900cb00bc032c9b900cb1694032cb7d00cb079c032cb9300cb018c032cb8900cb11f4032cb7500cb26ac032c54500cb011c032c3d100cb0f8c032c12900cb0384032c20f00cb1fa4032c4cd00cb0e34032c2a100cb215c032c5c300cb2e2c032cb8500cb0734032ca1f00cb20a4032c26d00cb02c413d406396fe018e5cb8063805e018e5ba806391461512017c54b005f018c017c02f00cb086c5c1405590ae2e12017c00b005f2e5c017c0f1005f00bc02ac05500cb2e14032c21300c5015642b80558f1e1112017c063005f2e74017cb89005f2e5c017c00b005f2dfc017c009005f079c017cb93005f03c4017cb6f005f0b3c017c4f3005f13c4017c281005f17d4017c47d005f0784017c8d7005f12fc017c653005f17cc017c395005f2e54017c3a9005f2df4017c819005f0174017c9f9005f27b4017c055005f2e2c017c52f005f14c4017c2ad005f03bc017c08b005f0364017c0c5005f000c017c23f005f0a1c017c0c3005f0e24017c2a9005f0194017c00d005f00bc0a0c26d0283084c0a0c4cd02830b9c0a0cb850283083c0a0c22302830b6c0a0c3170283215c0a0c14102eb01b40bac74904d10156107805590960152078c54b01e3018c078c0f102eb086c5c140f1801603c65bf80f1801203c60788175973e05d62948175971605d629381758a4a05d6031817582ea08164508205913e08165ce8205972e08160f382058bea08165c982058b5a081607b82058a4208162d88205925e08163b58205872a08161d4820596fa081612a820587ba081600f81b184720a420bac54b02eb002c0bac0f102eb2e7c0bac20f02eb14a40bac92104cd03c603180f181e205d610d8b8281e32e7c078cb9d01e32e24078c4eb01e32dfc078cb9701e3002c078c00901e3079c078cb93059d03461f480d187ca0346248872c80c7018c2a54089835a0c92031cb9700c7018c044c08901a32e7c068cb6f01a3083c09240898016022603180898a5202265c5808990960226107814a80c72e74031c06301132e14044c00b01132dfc044cb9701131274044c85701132e24044c08901a32e0c068c54101a32e7c068cb6f130902265c2808990ae02265ce80898f1e022613b8089973e0226275851e80c7018c044c20d1705018e14080638a8a018e1f1806387a2018e1f48063972e018e5c4806396fe018e0f08063973a018e00580638012018e0f38063872a018e5c9806396fa018e23e8063865a018e25f80638746018e12a80638112018e5b7806389b2018e09480639716018e2668063841e018e0778063847e018e2ff8063847a018e15480639052018a044cb9701132dfc044c1e10113002c044c39501132df4044c54501130f44044cb9d01130024044c1e701132e4c044c47d011312fc044c3a301130314044c3e301130954044c65301130174044c32d01130224068c3e901a32e7c068c52501a314a4068c4eb01a32e2c068c84b01a30344078c17501e3154c078c18101e31334078c35501e30eec078c30501e30c1c078c36301e30814078c88101e31d0c078c46701e300e4078c3f701e3101c078c1b110cd03465be80d180ba03462c980d181a203c2140cb9705032ddc140cb7f0503078449d427793e20e3207dcd1701f72dfc07dc7b701f703ec13bc7a504ef193422f426f9bbe09be0548dc684d328a45c242678f9622b20d4cb53035109060b385e884630b8443d422196fe08860058221872a08862f5835c840717cc101c133111d07d6499872c83cf2dfc0f3c9a906ad07865ce81e18b9e07864d481e1925a12fa0e5c60d039714dc0e5ce5d03970b4c0e5c533088107065c481c181b2190a0d5c7af0d9906060ba8181831a09b204cc099172905e61e38b8882df083c0b7c213071905661208b8a8297217c3b841258f961ae2005c00b172d02ae3b580ab81561472068c5a501a3224c19340cb90b6102a031c0631069031e26483848173150c1c240938d620e12048c04b007101be6f1834e806336ac179401f88d22e7200ecb75003b086c5c6400b801600765c3801d803a007e5cf801f96d6007e5b7801f96ce007e2a2801f91ae007e2a5801f971a007e5ce801f87a2007e1f1801f972a007e258801f96fe007e00f8031859e00c623e8031877200c63b5803180fe00c62bb803184aa00c611b8031847200c60248031818e00c611a8031809600c65c48031884a00c65c5803190f200c60be80318e9a00c65c18031841e00c61098031970a00c60378031812600c60578031905200c60c08031899a00c60468090803f002c00fc01d003f2e7c00fcb7f003f151400fc8d7003f2e5400fc3e9003f30f400fc3451725007600f801d841e00765c3801d8d7e00760ac801d970600760a5801d806200765c6801d973a0076167801d8426007623e801d89ce0076275801d89d200765bf801d970a00763b5801d971200762bb801d803a02e61d480b984aa02e611a80b98472)) (q (ReplayFast.packedGroup 6 0xf560fc816e85b33c2c16c4265807609960358264878f0f941e3c491172d01860308b84834306fc0d042ff83260bfa198c65116fd0bbe5ca82ef96fa0bbe177833080c301845c1415d82ba2e7a1dbca67125103360668b80847308e45c341d983b22e0a047c613011d06ae0d58b8683c326ac0f0414b82962e32168c9ab05a10ece1e789a28147028c5c143b1913a194a1d7c4db17390e861be83b084cf099c5c6421d843a2e321cfc5f500150e4e0178b8c837b1e940de42ff832e0bfa1c2c2f9070b15d4018438196fe0e065738381847a1ea217fc64d05ff0bfc5c043798f4a0de6163837986ce0de61bc8d4286ff164c12a40098c2a00260048b8086fb173c5cb426f8ff612e20fac61903eb187c0face5d03eb392c0fac53303eb09bc3e64127972e049e0fa8454819b25b4066c0cd024f0314093c0ef024f0f4409341f5933e23a202dc05b16fd072e5cb81cb93e607d20c2c2e5030b06140e5437985fe02521b8cb9706e324dc27a43638752148a1b0cb7f06c313b41b0c34706c3264c11e435f87460d7e23b852286bb2e1c1aec18909c506d65c481b589e206d2065c0cb17190d5e3d6835787020d5e1bf839286ab2dd45cb432f83260cbe0bd832f96fe0cbe11e86528547213c151c84b036d018e5cb8063841e018e0df80638436018e20580638546018e031832f883a2e2a196c545065b0994196c3e104b10cae269832b88ca0f52194cb7f065300bc194cb810653278c194c653065317cc194c0bf065306fc194c20f065322b4194c13d06532e5c194c72b06532e54194c3e706531964194c7290653059c194c31306531f0c2a543278ca60c9e1e984e0864b12245ca431d877a104a18cc3e906330f94311431597020c562f1810d972e04365c0810d93ae04320cecb81033b178c0ce41eb83c607ae0f583ea86272e04189c4590d3d0c361f48544861322fc5cf43078a660c1e6dd820c860b2a7424242ff9a520bfe4538d2685e33c34178cf0505e33c9c24342d99e4a0b6679182d991d63c12162c3cf04a90b0e5c082c38d4a0b0e4ea828c85832cbc20a42bf973a0afe23782bf91ba09b2151cb6f05470a245cf42a1879e153a14fc66b17150a4682180c685132e24144cbdd05130a24148c8c705232dd45cb428d97020a3612b828d939e1faa144c54117390a1e11b82608473095411cc0c904710a064048281970a0a061cf8277804209de0fb8400847308e448b4267837e182a123c353048f0dac515423d8c0e258a091c5b5024508ee5bf823b8b9208ee2f88970840b08145c041d583aa2e2a10ec02f043b2e0410ec78f019508363d2820d858e083617c820d9bc608361b7820d9c9e083630c820d8cae083635d820d9b5608366e2820d9bbe08363e6820d9c960836306820d8caa08363a7820d9e160836014820d9ca60836312820d8cba0836263820d86b2083633f820d8c9e0836787820d8f2a08360a0820d8002083611d820d941a0836081821c83a711640e9c1d3174508162d585e083b31b644be41d393661dea0dcc227037316440dcc6df037309440dcc1ff0b8d06865bf81a1805e06865c081a1912a06862ec81a18c2606862d281a18b6e068626981a1897206860d081b9837207620e6cbbb072d06fe42d81bf90ae06de0058b80834b13ec1324175970205d60ca8175833605d630387ea82df19240b7c8e302df2e240b7c8411705056e2ec815b8c26134a0a0cf0f0821023e5be808f819e023e30a808f8b36023a008c46d002104960178b8c81e3025c078c25701e3074c3f54097836e025e0e285f281172e0c045cacb01170f042ac4065a062031a031c85f0ee101565668b28808f1694023c05d16f900be2a5802f808e00be5c1802f843600be005802f972e00be017805596ea015602a8063970a018e42b8063841e0e3202ac04700ab08345c14047972e011e5bf8047805e011e4d580478016011e00480479372011e5ba804780aa011e0318047808e01960df8065824a01965c580658e3e0196294841e80c7018c023c00b008f17d4023cb97008f00bc023cb75008f2dfc023c9ab008f0154023c823008f0024023c9b9008f1694023cb7d008f079c023cb93008f0a24023c213008f2e14023c857008f1e3c023c269008f086c023c04700cb22b4032c82100cb056c032c3bf00cb1964032c5bf00cb24cc2f44063972e018e017806396ea018e00580638116018e5c2806396fe018e5cb8063805e018e5ba80638016018e00480639372018e2d2806396fa018e0318065930201966dd806583ce01965c980658512019675d80659cba01965c480659356019602a8065904601968188065a026019678b80658b5e01962f98065817e019668b8065a086019646b80658a8a019619680659e8e01961e8806587c6019646580659fa2019640c80658432019609f8065841e01960b780658ab6019635c8065854201966a180658f8601965c58065908601962948065848e01965cf8065812601964228065918a01965a680658d5e01961ec80658d6a01963ee81a480ab2e5c02ac02f00ab2dd402ac00b00ab019402ac09700ab083c02ac21300ab0154133409780ca025e5cb8097805e025e5ba8097841e0492032c00b00cb2dfc032cb9700cb0024032c02f00cb26e4032c5a500cb2df4032c1e700cb2e4c032c28900cb019404bc5f5012f) (q (ReplayFast.packedGroup 6 0x5840e9c56103a70cc44114161841e058610d8161811205865c181618266058653381618de605862f78161818205865c38161972e05865bb8161837e05860b58161820205860b78161972a05862a5816191ae05865c08161942205862e4816182be05862df81619746058649b8161842605820b7c21b02df2e0c0b7ca6702df2e5c0b7cb7702df06fc0b7c08902df083c0b7c21302df24fc0b0c8c3158d04f6107813d843604f6044813d826604f616b813d85b604f65c1813d94ce04f6379813d8bde04f6060813d970e04f65cb813d96ee04f60df813d96fe04f6017813d801204f64d5813d828e04f62d7813d970204f62c3813d8be604f626a813d82c204f609e81d282672e1c099cb9702672ddc099c21b02672e0c099c1bf02670224099c2d702670b6c099c20f02672e74099c4c1026705bc099c60902670df4099cb7f026700bc099c58702670024099c14702672e04099c161026723d4099c54d026717cc099c65302672e2c099c13303e704f40f9c0bf03e716bc0f9c54b03e714a40f9c1d303e72e7c0f9c93708c505be10d816f970605be0b781f383422df20b7c20f02df086c0b7c08902df1bcc0b7c5ed02df03040b7cb9702df2ddc0b7c4c102df2e740b7cb8702df06fc0b7c1f302df2e0c0b7c2d702df0b6c0b7cb7f02df16bc0b7c00902df161c0b7c54d02df057c0b7c7f302df23d40b7cb8902df2e2c0b7c4eb02df13cc0b7c0cd02df2e7c0b7c87102df00bc0b7cb9f02df2e5c0b7c72b02df2e540b7c1d302df0f9c1b8416b837e125a0b4cb8302d31df40b4c60902d30df42f3416190d205860af816190de05865c481618de605865cf816189d60a120a3cb87028f002436940d3970e034e06488e68113084c044cb8501130224069cb9d01a705f4069cb9701a72dd4069c567065102261098089970a022604480d382fa034e10d80d3893e034e5c180d3970e034e00580d384c2034e20680d38dae034e06780d38082034e5be80d381a6051e5bf8147972e051e3958147925e051e0f38147972a051e32981479726051e023814785c2051e23e814786b6051e2a2814780fa0b12097c16902c103ee008826c811306fc044c2131709014e5bf80539716014e3468053970a014e3a080539bde014e01480538d7a014e005805390a2014e5b38053973e014e00e80539b76014e5b880538172014e5ba80539d7a014e61c8053804a014e7418053841e014e0048053875a014e78b805391ae014e5ca80539e8e014e07380538e7a014e39b80538e62014e39f80538782014e1e5805391aa014e06080538b5e014e23d80538112014e3f880539596014e5668053961a014e2098053932a014e2f980539a2e014e07d80538042014e0b7805380a604be72e812f90ca04be7e8812f849204be108812f8f1a04be77e812f9bc604be327812f8f2e04be1b7812f8f3e04be72a812f8c4a04be32e812f898e04be786812f9e4e04be79f812f899e04be2c1812f9fae04be1bd812f828e04be79d812f9e4604be784812f8d7604be32b812f8c3204be728812f8f9a04be6ef812f9b8a04be6d5812f858e04be0de812f9a8604be3b2812f8bc604be4eb83da8113002c044c68d01132e14044c20f01130074044cb8b01132144044c0090113235c044cb950113039c044c73701131cfc044c3c101130d24044cb7d01132354044c5af01130f2c044c0c101130eb4044cb9301132d9c044cb9f011330e4044c02501131ffc044c7b301130224097c429025f0f74097c9c5025f0ee4097c4eb0ddd02265c580898d1a02260058089970a022642880898012022646b8089972a022607380899062022641980898f62022639e80898e6202261078089803a022639f808996ce02265cf8089811204be61c812f959604be566812f928a04be224812f8be604be320812f8c6e04be29f812f871204be37b825681130aec044c2b3004b0e4c012c0250113086c5c140258112009620f8025970a0096012812f874a04ba012cc13004904be107812f971204be5c5812f96fe04be005812f801204be2f9812f8c7a04be5cb812f886a04be1cd812f811204be1fe812f8f4e04be097816b8fe205ae20f816b970a05ae1fb816b820205ae3bb816b8e7a05ae46b816b972a05ae1c4816b972a05ae2cf816b970a05ae5cb816b8eee05ae075816b8e6205ae499816b8e8605ae29f816b82d610860d6870887ef0e941fb441f84260e4a097cb8b025f0e4c097c00b025f2144097c21317090226044812e883321e45cf412f872604be1098b8481130ff4044c00b01132e24044cb8b01131e9c044c85101130e4c044cb7f011300bc044cb9701130024044c411011304bc044cb8301131514044c3e901130f94044cb9501130e94044c3f7011317cc044c39b011310d4044c5af0113167c044c41901131d0c044c41f01131cf4044c73101131e8c044c0890a7d107e48780e688332dfc20cc59f083316bc20cc00b0833002420cc43508332e2c20cc85108330e4c20cc93308331e8c20cc21301cd0e965cb83a596fe0e9644e83a5925e2e72097c21b072504b6046812d825e04b609683a587ca0e92209cb85082709a4209c73708271cfc045441180121fc2203c0090ad90ff61fe8407873e0e4a1fecb8307fb086c09243f780160fde32983f780122dfa1ecc1f707b307f40b743d583da) (ReplayFast.packedGroup 6 0xb5e6e282d79b8e0b5e6de82d78a6602a2162cb7f058b00240f34285972e0a1649c828593ae1152123c0ad099907ce45e81f2848314c42a541f395a21b220dcc0090371074e5c181d389a2074e36d83ac8373002c0dccb810373033c0dcc61311ed06de4d589dc834b21440d2c855036d05be107816f843605be1408b8282d700a40b5c7b702d70b1c0b5c09502d70b940b5c2f302d7378c0b5c36f02d739540b5c06702d7371c0b5cddf02d71f340b5ce5102d7189c0b5c65d02d7131c0b5c6bd02d719fc0b5c64f02d71a1c0b5c2d302d739340b5c61f02d7195c0b5c6bb02d73c3c0b5c79502d705040b5c18502d7091c0b5c06702d71a1c0b5c2d302d71a240b5c57d02d714cc72e41598ca6056626e84b882af055c4ba414580c62e32065c20f01972e14065c14501970074065c21b0197032c0acc125170105165c181458b6a15aa099c2dd009f013c099c213170902263d98158809f0224027c1bf009f04cc027cb87009f013c0a2c14502d72e740b5cb7f02d700bc0b5c14702d700240b5cacd02d72e5c0b5c9ab02d70c340b5c3f50be505a65c181698bd205a65d181698dca05a606f865e82c31b7c0b0c2510b8d05160278145826605165c38145843605160df81458112051616b814585b60516107814582c205165cf814596fe05160178145970205162c3814590de05164388145873205165cb81458f320516497814482c325340b0cb8b02c3013c0b0c13302c306fc0b0c08902c30b5c0b0c2db02c32e1c0b0cb7f02c300bc0b0c00902c3161c0b0c54d02c3209c0b0c3990d49013e099804f970e013e0278161843605865c18161811205861078161972e05865ba816196de05865cf8161973a05860df816196fe058601781618012058607b81618e5605860f381618a3e05865ca8161972605862a581618aa210b2099c13302c300bc5c04133811204ce1078133840e04ce5cb8133861a04ce5bf8133843604ce5c18133837e04ce2a281338a9604ce04381338266058644c816196ea05865b78161811e05865cf816181ee05864a681618a4a05862b981618ed6058603f81618a3e0586012816180e6058612a81618772058644a816196fa058606481618362058600f8161800e05860c78161878a1092099c0890267083c099c54b02672e5c099c30d02672dfc099c2130267086c099cb83026706fc099c2d702670b6c099c58702671f0c099c5bf02670784099c02f02670514099c6df02670404099c6a3026703f409941458ba605162e48145813a0516394814582ce196209ec531054104ce32c81338b0e04ce394813382720902080c6e3020306e4372409d96fe02765c1809d974602762f4809d86da1b92047cb9d011f2dd45cb404f8202013e54a804f972a013e546804f9526013e10d804f9706013e0df804f8112013e16b804f841e013e2a2804f809e023e2a5808f972e023e1f4808f87c2023e1e7808f9702023e5bb808f9422023e3e5808f8b7e023e3e1808f9712023e04e808f973a023e533808f8bde023e250808f8de6023e4a2808f9156023e5c9808f8182023e099808f81b2023e5bf808f9356023e023808f8e52023e448808f8be6023e410808f8ec2023e22c808f811e04f65a6813d881e0c8a099cb9d026709fc099c3b902671d84099c9ab16fd0276080809d8a9602760df809d972e0276107809d809e02765c0809d942202763e1809d8b7e02765bb809d8a8a02761f4809d840e027610d809d97060276044809d85ae027604e8133970e04ce0b4813396fe04ce5c38133801204ce2cf81338a9a04ce3528133862604ce413813386e204ce5c58133929a2e7a04ec1bf013b2e5c04eca11013b1f2c04ecb89013b1f0c04ec7c9013b16fc04ecb77013b2e0c04ecb7f013b068404ec09d02672df4099cb93026704f4099c27102670b3c099ca67026717bc099c9ab026726fc099c5af0267167c099c891026708dc099c22b026711745d14101837e04061078101972e04065bb8101915a04060808133898204ce5ce81338266051610d8145970605162a58145827a05160d08b7c827b1f2c09ecb89027b13c409ec4f3027b23d409ecb8b027b14a409ecb9f027b1f2409ec339027b032409ec67d034904065cb810196ee040610d8101970604060df810181120406107810194ce04062f781018de604060608101820204f6005813d942204f60af813d8a8a04f61f4813d82c204f609e8145827205160a2816b8d4a05ae198872882c32e5c0b0c93702c32b1c0b0c16d0e5904f6005813d970204f6107813d862604f622c813d819e04f648885908203083c080c21b02030224080cb830203299c080c6f3020317bc080c0c102032e5c080cb77020306fc080c13d020305ac080c16f020304040b0cb9502c3152c0b0c8d702c32e040b0ca1102c317240b0c15f02c316fc0b0cba302c3159c26a413d843604f6044813d970604f6533813d972e04f65bb813d837e04f6565813d827a0586594816182c2074e3f881d380122dfa0b0c3b902c3001c0b0c20f02c3086c0b0c08902c32e0c0b0ca6702c31bcc0b0c13302c32e5c0b0cb7702c306fc0b0c2d702c308dc0b0c7fd02c326fc0b0c54b02c31f24456413d972e04f64d58b7e82672e5c099cb770267086c099cb83026706fc099c08902672e1c099c133027b17bc09ec13d02c3)))) (q (q (ReplayFast.packedGroup 6 0x9f605f827d8b5e09f65c9827d93ca09f609f827d959a09f6447827d8a1609f6001827d971209f612a827d89e6128a09fc213027f014c09fcb9f027f002c09fcb29027f0ee409fcadf027f2e2409fc0e1027f04fc13ec2ad04fb0a0c13ec4b704fb08ac3a9413f80a604fe5cf813f972e04fe394813f93ee04fe0e5813f971604fe0d2813f8f4604fe112826881ab00845c5406f970601be5cb806f96fe01be4d5806f8a8a01be1f2806f972a01be1cf806f801601be411806f80de03565c580d581aa04fe0d2813f87be04fe10980e681ab084c5c2406f8b0201be005806f96fe01be004806f970601be068806f8a8a01be1e8806f87c601be5cb806f935601be300806f80a601be5cf806f861e01be3b0806f877201be06a806f9c8201be5c4806f904601be17e806fa08601be049806fa06201be357806f827e01be68b806f8dda01be566806f86f201be1f4806f873e01be017806f9d7a01be0fe806f9a8601be037827d834a09f6101854c80df1514037c3b500df084c037cdef00dd07f601781fd823a23f206acb8901ab0ab406ac22b050501be78b806f9b7601be17c806f941e01be03780d58d7a035672e80d59d0a03563c680d58c9e03566f180d5970603562a280d587a203561f180d58dda035607c80d5812a035617280d59b8a035619180d59caa035631280d58cba035626380d58f3a035672780d58c32035632b80d58d7603560a080d5800203566ef80d59712035615680d5972603561f280d59e8e03565ca80d5873e035680980d580a603565cf80d5972e035646280d59fa203560c280d58f9a035632a80d59c9603563a780d585b203561a180d59e8203560fe80d587b203564c180d58152035635a80d58706035680580d5a012035617d80d5895a035612a80d5844a035611f80d5891a03564a280d58446035600c80d584fa035606a8300827f2dfc09fc545027f2e5c09fc9ab027f0fa432c40d181a204fe5ce813f96fe04fe5cb813f935604fe24985448043069401040538a96014e2948053804a014e029813f973a04fe275813f972e04fe005813f8626147a029c54b00a714a4029cb8b00a7014c09fc2a3027f069409fc6611709014e005805386f6014e5c180538a8a014e1f28053972a014e5cb805387d2014e2a580538a52014e5c580538712014e1cf8053805e014e1078053921e014e5c2805384d2014e44e805380a604fe5bf813f8e6204fe39e813f8cb204fe394813f801204fe499813f928204fe2f9813f827e02721c5cb8307170f044a24389805e2e321bdc02f118d0dc610382b486bb1ccc1aec72f07810d5e35a835786ae0d76805835da0120d76308835d895e0bd2125c2ad026505e61258774824f0ee4093cadf0a3d0346068812784362e0a068cb9701a3002c068c2c501a32e4c068c54b01a30344093c12702f32e7c0bcc4eb02f314a401241278a8a049e46b8127859e049e1f4812787162e52068cb9701a32dac068c35d01a32dfc068c00b01a31514068c8d701a30fa4068c3d101a30f1c068c49301a30344093c8a3024f2e54093c12702f30df40bcc2d102f314740bcc00302f32e0c0bcc25502f313cc0bc4191971206460fb819183fa06461c88191832215621b6c2e100710d761f1854486071e94181c09506070d9c181cdab06073714181c0a90607180c181c1d70607392c181c60d06071954181c74f06071744181cf1f06070d4c181cf0506071a24181c2fb06070b4c181c43906070064181c3030a9501c60388350869b0b641a6c6b7069b0d0c1a6c6b5069b087c1a6cefd05e10a2e4a0828b8bae0a2e3c8828a82f327940bcc9ed02f324fc0bccb6b02f32dfc0bcc00902f32e240bcc19502f31eac0bcc62f02f312e40bcc93d02f31c4c0bcc71702f31bc40bcc6fd02f31e2c0bccac702f32d4c0bccb4902f103d65ca80f5927e03d65b580f596fe03d600480f5971203d64eb80f591da03d609380f5839603d60cf80f58f5603d631780f589da03d649e80f58b3e03d62d780f58dea03d637880f58dfa03d624280f5891603d622b80f58f1603d607a860486932dfc1a4c39b069300241a4c63d05190ce61078339893e0ce610d88d88663252c198c93508b50ca636a877e84df09bc372432386de0c8e4ff834c862711fc189c47d06272e0c189c2c517250c362d286e2860f083c1c642db93162dfa0f4c5310541075611b876c836b2e1c0dac4e3036b2eec12f415b82b62e020c4c36f03130d340c4cdf103131d046ef403f807e06261098b8c82ab05545c041738a52152a0aac9d7115100fe01f8155805e2e0201fc2a3007f216401fc155007d02161838b82807f2e7401fc20f007f2dfc01fc173007f2e2401fc22b007f143c01fc4e3007f0e5c01fcb83007f05f401fc1e9007f2eec01fc189007f0d5401fcb7d007f17fc01fc5a5007f075401fc2a9007f1b9401fc545007f00fc042c1af010905ce5ce8173809e05ce107817386aa05ce35c817390d605ce25a8b9e82ab05540b9c85902e70a8c0b9c173036b10745cb4173809e05ce10781738d7205ce26f817382e606d610781b5971206d611581b58a1e06d627181b586ba06d61cb81b583aa06d65c181b582fa06d65dd81b584da06d65be81b5836a0b6e4cd86e482e721ac0b9c4b5173d055642c815582e60556119826082a30e840a8c15502a1) (ReplayFast.packedGroup 6 0x144006c6af001b0954006c2f7001b0314006c6b5001b0064006c095001b14e4006c367001b36ac006cdc5001b0364006c0ef001b08fc006c8fd001b03a4006c475001b030c006c143001b0524006c2e7001b004c006c00d022b2e8408ac14f099903565c280d5834a0352074c0ef01d308fc074c967063d03666dd80d987aa036610880d98b0a03666f280d986de036672a80d98d7a036630180d98f9a036672880d98c4e03661bb80d98c9e036614e80d983da03660fc80d980a603665cf80d99712036672d80d9804a03662ac80d98c32036610f80d986ea036677e80d9898e03663cb80d99e1a036679380d98002036608a80d99c8203661ee80d983620c7a059c0d90c7d01be5bf806f972e01be005806f86fa01be4d5806f973a01be189876a8043083c010c02100df084c5c2402180de00865ce802196fe00865cb8021804224ba02dc35306ad00865c1802181a200862a2802187a200861f1802180de00865ce8021801600865bf8021873e008607b8021972e008603f802184aa00860018021816600860298021973e008609380218012008621a8021805e008675e80219b76008629980218422008668b80218dda00863d2802180b60086012802181f2008604a802186ce00866d580219b8a00866f28021869e008619180219caa008635e80219cb60086312802186ee00863278021a08600860498021a0660086357802187ca00867a38021972a00861f48021a026008646280219fa2008616280218396008632980218be600861ca80218e52008644d80219e2e00862d780218b3e008631e802180320086109802183e6008609880218a7200866f7802190fe008601080e98de603a630180e983ae03a634380e99d0a03a628b80e99ca203a616980e98cba03a653a80e98c3203a672680e9898e03a632280e98cae03a630680e98f3a03a619b80e98d7603a632a80e99dfa03a678480e98e9e03a679180e9869a03a617880e983520e4202dcb9d00b7002c02dcb7f00b70e7c02dc0f700b72e5c02dc54500b70f9402dcb9500b70f8c02dc3d100b70fa402dc00900b7014c02dcb9f00b7016c074cb8b01d30694074c56d01d30784074c51f01d30124074c43501d3194c074c22101d3072c074c5af01d3167c06ac7a304d1016e5cb805b8a8a016e1f1805b87a2016e1f4805b8016016e5bf805b8012016e017805b80a6016e5cf805b91fa016e0a1805b8292016e087805b822e016e02d80d588ea03565c980d581d203560f080d58a3e035609380d584aa03562f980d5872a035607080d58252035613980d5901a03565be80d58186035600980d5801a03565d080d5840e035626680d5895a1442059cb7f01672e5c059c1e101672e24059c0d1016701bc059cb9d0167002c059cb8301672dfc059c39f016703dc059c54501670f94059cb9501670f8c059c3d101670fa4059c0090167014c059cb9f016702cc06ac1f701ab07bc06ac1f301ab10fc06acb9301ab03a406ac25501ab000c44d40b3971202ce5ce80b3801602ce5bf80b3873e02ce07b80b38a8a02ce1f280b3972a02ce1f180b387a202ce1f480b3801202ce01780b381aa02ce0a180b3829202ce08780b3822e02ce02d80b3862202ce1ca80b38cb202ce07080b3972602ce5be80b3877602ce10980b381d202ce01080b384aa02ce5c580b3847e02ce15680b3818602ce05e80b388ea02ce05981fd802e07f600981fd801a07f613681fd974207f626681fd85ce053e036831681ab276c06ac8fd01a904c62428131815e2072037c0d100df2e0c037c21300df37bc037c06f02632984098cb9702632dfc098c9ab026309f4098c87f026329b4098cb9302631204098c54502630f94098cb9502630f8c098c3d102630fa4098c39f0263404c098c02f02633af4098c00b02630024098cd17026336ec098c0530263024c098cb9f0263410c098c653026317cc098c39502631ca4098c6590263072c098c12902631c7c098c717026316bc098c047026327dc098c9ed02632794098cda3026305a4098c9a70263080c098c50b02630f34098cb89026334a4098c14f026340c4098c6af026304c40fecd4303fb21740fec1fd0ead04c678b8131805204c610881319bc604c61b781319caa04c635e81318dda04c63d28131858e04c66d581319b8a04c604a8131815204c630181318f9a04c672881318c4e04c61bb81318c9e04c6343813185a604c672681318c3e04c61ba8131898e04c63ce8131972e04c6394813193ca04c65be8131972604c646281319fa204c644781318a1604c6001813182620c3e72e830f84aa0c3e219830f8c1a0c3e17d830f80fa0c3e1a8830f86e60c3e173830f86d60c3e35d830f905e0c3e3a7830f892a1ad20a7c053029f2e7c0a7cb97029f2dfc0a7c9ab029f1ca40a7c9e5029f12040a7c00b029f00240a7cb11029f2c1c0a7c6c9029f080c0a7c88f029f053c187c003061f0954187c4f312fd05a65c1816994c205a64858169921a05a640e81698eea05a61ae8168829f014c0a7cb9f029f223c0a7c003029d09f61098b8480df00bc037c06f04fb237c5c2406f970601be5cb806f80de09f65bf827d935609f62a2827d87ca09f65ca827d87c609f61e8827d87d209f61cf827d801609f6004827d80a609f65cf827d8be609f61d8827d80b609f6189827d8e52)) (q (ReplayFast.packedGroup 6 0xae049802ba06600ae357802b9d7a00ae809802b918a00ae7e8802b836200ae121802b9c8200ae015802f81da00be344802f86a600be2e8802f9e7a0d5a016c013005b014c016cb9f005b2e5c016cb6b0059003e009800f8a8a003e1e8800f80a6003e5cf800f972e003e5b3800f804a003e5b5800f973a003e23e800f8a36003e062800f87c6003e12a800f859e003e278800f821e003e08e800f9a86003e007802f848600b6136802d82421332007cb83001f004c007c545001f0f8c007c053001f2e7c007cb97001f2d9c007c025001f2dbc007cb6b001f2e2c007cb9d001f11f4007c51b001f0bdc007cd17001f1d04007c1a5001f0f44007c219001f3a0c007d043001f024c007d033001f1abc007cebd001f404c007c8c5001f3f44007cdbb001f001c007c3dd001f3904007c1ab001f05ac4f0400d80260036029800d973e00365c1800d8a8a00365cb800d96ce00365ce800d96de00365c6800d96d6003661e800d87ca00365ca800d87c600361e8800d87d20036005800d805e0036028800d86fa003622a800d8f7600361dd800d926600364a0800d842600365c9800d88fa00361d1800d96fe003612a800d80120036329800d8be600361ca800d808e00362cf800d816600365be800d818a0036006800f8286003e0a4800f8232003e016800f85ce003e266800f862e003e01c800f8412003e007805b80da219a016c013005b1514016c11d005b350c016c053005b2e7c016cb97005b2dbc016cb8d005b0524016c143005b0f44016cb7d005b0314016c3e3005b0954016cb93005b0f94016cb95005b084c016c941005b24cc016c3bb005b016c016c20f0059016e009805b8a8a016e1e8805b818a016e1f1805b84aa016e5cb805b80a6016e5cf805b96ce016e5ce805b859e016e27880e8805b004c016c053005b2e7c016cb83005b1514016cb97005b2dbc016cdef005b0f8c016c3d1005b2dfc016c6ed005b345c016c019005b2df4016c00b005b0024016cb6b005b2d9c016cb9d005b2e4c016c47d005b2e34016c39f005b0f94016cb95005b2e24016ce5b005b14cc016c435005b0354016c02d00b7390402dc1b100b70b3c02dc247063d00b6009802d8a8a00b61f2802d9e8e00b6029802d973e00b65cb802d96de00b675e802d9b7600b607c802d8f6e00b604a802d86ce00b617c802d8b0a00b6165802d9b8a00b66f2802d864600b672a802d80ce00b6301802d83ae00b6728802d8c4e00b630c802d86ea00b6263802d9d0a00b632b802d8d7600b60a0802d887200b6169802d9c9a00b6306802d8caa00b63a7802d85b200b67a0802d899e00b678b802d972600b6821802d812600b65b3802da06600b6357802d96d600b6809802d918a00b67e8802d87c600b6180802d860600b60ee802d8d1200b6016805b9e7a016a006cb83001b004c006c545001b0f44006cb7d001b0314006c3e3001b0954006c019001b2dfc006c6ed001b002c006c009001b03bc006cd17001b014c006cb9f001b2e5c006cb6b001b2d9c006cb9d001b2e4c006c47d001b37bc006cf17001b2dbc006cb8d001b0e7c006c3e5001b2e54006c24b001b15a4006c133001b04b4006cb89001b0034037c2bd00df10d4037c0d500df3a14037c06f00e301c403cc85d00f306442004071802601c60298071973e01c65c180718a8a01c65cb807196de01c675e80719b7601c607c80718f6e01c604a807186ce01c617c80718b0a01c616580719b8a01c66f28071864601c672a8071971a01c65b38071849601c672d80718c4a01c632e8071898e01c65c480718a6601c629c80718c0601c60eb80719ca201c630c80718cae01c635d8071828201c635e807186ee01c632780718f3a01c65b58071844601c60998071856201c61578071a08601c60498071a06601c63578071a02601c6462807187ca01c67a380719fa201c66a18071819a01c621c807180f201c6169807185ea01c672680719e1201c630680719e4601c632a80719e8201c63a78071899e01c6782807185e201c678f80718d6a01c679e807186ae01c68058071a01201c61a98071894a01c2037cb8900df2e0c037c01300df2e5c037c05300df2e7c037cb6f00df2e34037cb6700df2e74037cb6b00df0e7c037cc3d00df002c037c00700df1334037c20700df0644037c127125501460298051802601465cf8051972e01465b38051973a0146005805186261daa017c013005f2e5c017c053005f2e7c017cb6f005f2e34017c2131709004e009812480432504155401381a2004e10780138016004e5c1801396fe004e1cf80138042004e0298013973e004e0fc801383da004e0fd8013887e004e5c980138426004e5c280139bde004e0378013875e004e07b8013972e004e2a2801387a2004e1f180138dda004e1f28013972a004e1f480138012004e01780139a2e004e0e580138ca6004e2f98013872a004e39480138252004e2d780138b3e004e023801393ee004e059801381aa004e5c58013801a004e52c80138716004e09f80138ab2004e13d8013959a004e5c48013911e004e2798972801b2df4006cb83001b3c5c006cb93001b07ec006c053001b2e7c006c1ed001b1adc006c3d5001b0a74006c7a5001b1514006c3e3001b0f44006c39f001b404c006cebd001b36ec006c093001b410c006d033001b) (q (ReplayFast.packedGroup 6 0x765cb801d85ea00765b3801d972a00765cf801d8a9600762a2801d87ce0076225801d88a60076095801d8a4a00761f0801d86320076005801d81de00760fe801d971600765be801d83da0076162801d85320076064801d84aa0076107801d803a02c61e580b18ad602c60d880b1818202c60af80b1840602c637480b18e8602c61dd80b1926a02c65c980b187ba02c61eb8442811f2e341aa408b8116023e1098b848117022c047cb9f011f2d9c5cb408b8fca022e586808b811e022e3ee808b840e022e229808b9716022e04580b1857a02c605880e1972a03860df80e1873203ba058c1f901632c24058cb0b01632b34058cacb01631f74058c7e501631f8c058c5450163112c058c3e101630b14058c29901630954058c1fb01632e24058c28901630384058c22f0163083c05841fb8fca13e2045c7dd01171f94045c7d101171d54045c34501172b34045cb8b01171054045c20901170a64045c08b03f713e45c4408b83f2022e0fd808b9612022e585808b9596022e3ee808b8fca022e3f1808b918e022e107808b892e022e4a2808b811609360df824d8a8a09365ca824d87c209361e7824d81c209361268254847f2e7411fcb71047f08fc3b043458eb20d161cc80ee843f2e1c10fc261043f0e5c10fc1f1043f2eec10fc21f16f90d0e0be834381aa13da19bc15916f90cc63e8833181aa0cbe11b81cc848b1d3c12242db972e0b6e5bf82db93560b6e0de87a8801b0cc4006428585b60032005c00b0d490216142800c801f0034007c00f01090b5e00782d68657002c1a440f581ea00320adc00b02b505560058154830b003c0c2432387020032190c32f00190c7e1b0800c863b0c74006431580160caa0fac00f03e90676005819c861f002c18a410d80160432181c8a7001908f611e800c82eb002c0ba423b84760032161c00b058508160058204851b002c14640f1801603c2106c00d041b003c106429f853e003205ac0b5001902a600780a885cb003c17242c7801e0b1a180c98d00190bde4f1800c85eb002c39542d38016270208fc11f00190b2e005869e8593146400642c58016151a15cc99d00190ade4c8800c83930724006405f80be0032083c10700190ac60058886855f179c00642ab80162252151c8f90019040e081800c853b23cc006428f80161faa143c5b7001909f62db800c84f716dc00642798016177213ac673001909ce333800c8497002c436424780162252121c2c9001908fe45c800c804f003c013422380162092033c00f00cd0886361800c843f16f40064219868e0032108c59d001908262d5800c8407116c00641fd801611720fbc459001907ce005843683df002c21141ed8ba600320f2c5c90019077e00586a483bb199400641d787da00320e5c00b0d4106fe2f1800c837b0ef400641ab93aa00320d4c9cf001906464eb800c82d70c8400641598bb200320a8c6950019053e30b800c8293303c006414390a6003209fc60f001904ce303800c8263184c006412d90ba0032093c66d00190496331800c82431a0c006411d8d16003208cc6710019045e334800c822b305c006410f8016134a07cc00b0d4503be005869e81db002c35340e987e2003206cc00d01b32e5c06cc61701b3181c06cc1e5047903561438b8681032dfc040c5b502b10136005804d809a0206040815081a30fa42a240cd801a033600580cd90ba188a009c013001903160ef83d2805708dc01540c394062e5a03cc7cd00f30d2c03ccdf100f31d043434071845e0e5a037c50300df12ec4ab4025837e00960128b8480b701bc02dcb8500b706fc02d406f804a016a036c2e100db063c1fc405b841e016e027840a80a72e1c029c26100a7152c029c20700a708dc029c28f0ea9014609a80518236205a016c00b005b00b45cb402f801a00be5bf802f935616da016c93f021900ae3d38396804b0a8c012cb8b004b0034012c859004b00fc5c34013972e004e5b58462801f002c6a0400d9702002e092800b8436002e009800b972e002e029800b973e002e5b7800b971a002e005800d84262e12005cb7f00170034005cb8b00171d04005c1a500172e0c005c01300171514005c3d100170f8c005c02500170864005ce8300172e5c005c05300172e7c005cb6f00172e34005cb6700172e74005cb6b00170e7c005cebd001730f4005c3e500172e54005c3e9001736ec005c00b001f0024007c345001f2e4c007cf17001f0b3c007c92f001f11f4007c51b001f345c007c395001f0ee4007c4f1001f1154007c0e1001f0bdc007c255001f06f4007cb7d001f0064007c3bb001f084c007c2f9001f0b2c007cdef001f1614007cde3001f3714007c6bd001f0dbc007cddf001f3954007c7cd001f19fc007ce51001f193c007c627001f1974007c4c7001f1e74007c00f005715a4015c133005709a4015c2bd00570adc015c2b9005709d4015c2790057088c015c73700573684015ce5d005714e4015c61900571a1c015c65700570b4c015c6bb00573934015c60d00571954015c74f005700ac016c02d005f1334017c20713dd00ae009802b8a8a00ae1f2802b9e8e00ae0a0802b85b200ae7a0802b899e00ae1e8802b80a600ae5cf802b972e00ae5b3802b804a00ae5b5802b973a00ae23e802b96de00ae28d802b818a00ae1f1802b84aa00ae741802ba086) (ReplayFast.packedGroup 6 0x61e1cb818780fa096203cc76100f3110c03cc46b0b1100ae13b802b9e2e00ae68b802b96fe00ae29a802b8f4a00ae163802b870a00ae13a802b812a00ae172802b85ae00ae6f2802b869e00ae0c4802b9caa00ae35e802b8a6600ae054802b972e00ae10d802b9b7600ae03c802b9ca200ae313802b86ee00ae004802b9c8600ae725802b8c3e00ae1ba802b8d0a00ae017802b96fa00ae142802b830e00ae0d0802b9d7a00ae263802b8f3a00ae3a0802b9bde00ae0c2802b86e600ae35d802b82fa00ae223802b82ee00ae099802b829e00ae061802b819e00ae2d7802b8b3e00ae5c9802b87ba00ae4d5802b9fa200ae821802b847a00ae191802b805606de81881b7861606de3b081b7973e06de05c81b796e206de35781b7a02606de0fe81b78dfa06de38981b7836e099600a8265929a14320fec20f12e900ae0c3802b82ee00ae0be802b87ba00ae23e802b805607f61cb81fd83fa0996107897483fb2e5c0fec6fd03fb1c4c0fec1b703fb2e540fec20703fb152c0fec3a703fb0d6c0fec29b03fb110c0fec1fd04c90a165bf828580120a16067842482470234091c1bf0247048c5ca427796fe09de5cb8277935609de2da827794da09de14282778f7209de1908277821609de0d4827783e609de31c82778c6609de0f2827783da09de13b82b78436256213bcb9704ef1bd413bc48504ef14fc4b2426b8f4e09ae005841084cb1ba4394425d8dd609764ba8122849f1fec424424d84262e12120c407170d085e0ef821787d20c520fdc01f03f72e740fdc35500b507e64658b8880f3180c03c41c98f620a320d8c0cf072d068e1f7842a821f1b7c087c831021d06865cb81a18342068e5ba81a283432e7400f4157877226fa0a5c17d0297085c0a5c0d5029709840a5c053029709ac38340a587c21512031c24f0fcd007e107801f804a007e027801f8ee2007e00f8063936e2e2200fc025003f052c00fc20f003f2e5c00fc04f003f1dc400fc157003f220400fc05b003f018c00fcb83003f068400fcb7d003f2dbc00fcb9f003f2dd400fc4eb003f0b3c00fc915003f029400fcb93003f007c0d8c1e70363033c12e4157972e055e02d81578626055e2b981b082972e5c0a5c05b029700940a5cb85029710740a5c04f02972e2c0a5c20f0297052c0abcb8902af15cc0abc31302ad06de0df8276836326dc5c441a3804a068e10781a3809e0e320afc19102bf0e9c5ca415796de055e2b98157973e055e2a581578fde055e29287ce82732e4c09cc5a1027323344d8401d96fe002e00e800b973a002e005813993562e5a005c7dd0017002c09cc01d02732e7409ccacd02731f9409cc13902af0e6407741398be604e607081398732077a070c11d06d1030608c80c1822e030610480c18b52030656e8b9e81172e2c045c119058100763ee801d8fca007600e808b8732077a00ec399003b0074045c7dd01171f94045cb9701170bd4045cb950117022c060c00b01831f8c060c0ef01830334060c08d01830794060c54b01830384060c2970183068c060cacd01831964060c729018304ec060c16701830724060c54501830f3c060c1390183079c5c94033971600ce37180338de600ce06080338066055e3d1875482732df409cc02302730eec09cc47d027301fc09cc08f02732dfc09cc6530273032409ccabf02732b1409ccac3027317a409cc05d0273055c4a340e1972e0386070813986fa04e6589813986261daa070c7e501c3002c070c72901c30f342f940b1841e0e32045c00b01171f74045c213060d017e5cb805f832206da019c1390067057c5d1401d970a007600e803384262e3200ec05b00171f74005c01d001700cc005cb9d00172e34005c05f00171f94005c3990017002c045cb9701171074045cb8b0117045c045c1190117022c058c20f0ee1022e5ce808b883a022e5c5808b91ea02c2019c77f006700cc045c08b01c30074070cb9d01c31f74070c7e501c303840d8c1bf036305640d8cb9503632df40d8c54b03630e640d8c5450363002c0d8c08703630f840d8cb970363045c0d8c11903632dac0d8c023036306c40fcc61b03f30c4c04741b1814e2dfa070c7dd01c31f94070c39901dd00ce0458033803a00ce5ce80338fba00ce3f28033973e00ce0708033970a00ce0fc803389ce00ce274803389d600ce5c48033806606c61cc80ee80670234019c1bf00670564019cb9500672df4019c54b00671494019c52700670324019c033036309b40d8c1b103f705dc0fdc26503f709540fdcb9303f70a5c0fdcb7f03f72e5c0fdc9a903f70cac2f9403396fa00ce0648033831e00ce1768033865a00ca0fcc01d03f32e740fcc1c903f300740fcc2cf03f32e4c0fcc7e503f3079c5cb40e1809e243a058c2cf01630adc5c9408b9716022e00e808b973a022e3f1808b811602c65cf80b1842602c610780b1816203863b580e181ee2dfa058cb8501630074058cb9d01631f74058c7e501630df4058cb9701632dac058c2f501632e54058c2410163152c058c3e70163186c058c54501630334058c07301632df4058c02301630c4c047c51f011f01fc047c4cd011f0954047c0c9011f06c4414408b929a2e2a00ec08f003b0074045c21317090076047801d96120076585801d959a0076565801d8fba00763f2801d8fa20076103801d8116))))) (q (q (q (ReplayFast.packedGroup 6 0x1962788065855e0196329806580ea019606780658546019612f80658b7601960248065971601961368065816a01961d98b9480c7018c032c48100cb1c5c032c02700cb2dfc032c76b00cb0844032c37d0ca5018e24080638e2e018e38780638e2a018e1138063804e018e03280638142018e5ce80638ed6018e28f806386fa018e27580639712018e1e1806389c2018e3fd8063900a018e22980639716018e031892681430694050c94d1715019603280a196fe01d601380758e2e01d62408075842201d63b5807586fa194a032c48100cb009c032c76b00cb0df4032c71700cb019403ac2af170d01962408065804e01963b5806586fa01960328075837e01d60468075973e01d638b8075814201d603a80b38ca602ce0a880b38c360cd2050cb7f01431204050c02701431dac050c37d014301fc050c065014306fc050cb9501430564050cb7d01430524050c22701431c5c050c0a101672e2c059c3df0167081c059c65301670a8c059c12103a902865bf80a1814202ce0048652814307a403cc25500f303244684065804e019638a80658e1e019638b80658e3201962408065820201960d28065825a01963b5806580fe01961be8065970e01965c580658a9601962a280658a620196039806584aa019611a806596fe01961518652807f2e7c01fc511007f30f43b44027804e00fe01f8065834a01965c5894c807f2e5c01fc027007f069401fcb8b007f04b401fcb87007f00fc032c14900cb019403ccb8900f306d403cc02f16f9019653080658786019638780658e2a0196530806580aa01961038065972e01965cf806596ce019638b806595be019610a806593ca0c7a02ac22902f100e629981f880572694190402794c2009e11380278e2a009e38780278e2e009e5cb80278812009e82180278426009e6f780278342009e0b080279d7a009e015802789fe009e53680279726009e533802782b2009e5be802787ba009e2408027837e009e5ca802786b6009e2668027811a009e17080278676009e05b8027864a009e1f08027879e009e1f4802783da009e0f28027972e009e38b802796fe009e4d580278dda009e00480278266009e0a7802789c2009e72180278166009e013803981be00e65c48039835e00e601c80558cb201563948055864e01560b38055838a01564f380558a0601560e08055859a255201ccb8900732d9c01cc4430073168c5cf40278e2e009e5cb802796fe009e4d5802789c2009e05080279a2e009e7e8802794ce009e113802794c2009e43f802794da009e38c80279b76009e29980278dea009e37d802788f6009e01380399d0a00e629f8039841a00e6394803996ce00e658b806480571c3c015cb8700571c5c015c02b00731b4c01ccb0f055d00ae0048b7e804f2984013c3c3004f089c013c717004f0694013c3df004f2e5c013cb7f004f26ac013c31f004f1384013c119004f2ccc013c805049d006e5cb801b8436006e5bf801b9356006e00d802789c2009e18f80278642009e085802792b2009e31c80278c66009e08c80278352009e0f980278dea009e0f2802783da009e29f80279746009e3a1802782c6009e392820680372dfc00dcb97003700bc00dcb7d003726ac00dc59f003716bc00dc02b003710d400dc4f9003717cc00dc62f00370a3400dc2c3003706ac00dc0390037006c013cb9f004f21e4013c455004f2d9c013c055004f1ca4013cb29004f059c013c207004f0cc4013c7a3004f090c013c8c9004f06d43aa401b8072006e5bf801b972e006e015801b85ea006e5ca801b84ee006e5c9801b805e006e5be801b89f2006e4d5801b8be6006e317801b851a006e0d5801b8596006e046801b864a006e1e7801b86b6006e161801b808e006e2d7801b8436006e1ee801b8036009e20b802780f2009e013812b885a04ae121812b96e2224200dc03900372dfc00dcb97003700ac00dc2f500372e5400dc27700372e4c00dc02f00372df400dc4f9003726ac00dc5f3003718bc00dc28d003706ac00dc2cb0037023400dc32500370f3c00dc29700370b8400dc35b00370b0c00dc0470037086c00dcdbb003714cc00dc5350037345c00dc1770037006c095c12302570c2c095c0c9025711f403e40279726009e170802786b6009e1ee80279356009e03c8027841e009e23e802784ba009e03e80c880372e5c00dc2f500372e5400dcb9300372df400dc08d00370c9400dc3cf00370b8400dc35b00373d2400dc04700373c5c00dc741003726ac00dcfd10037410c00dc275003705dc00dc01b004f048c013c593004f0324013c405004f0bec013c07d004f11f4013d031004f08fc013c761004f1bbc013c0c7004f1a34013c1fb004f002c013cdef004f3af4013c453004f390c013ce83004d00e65bf8039972e00e60158039935600e62f98039843600e6572803995be00e64008039902200e64058039807204ae10786f280732e7c01cc6d9007304ac2a5402b84ee00ae5c9802b96fe00ae023802b972e00ae017802b96fa00ae1ee802b935600ae067802b801200ae142802b82ee00ae0158039800a00e608c803983e600e60468039837e00e61928039972a00e61f0803986b600e617080398072061e0c381b7861606de5cf81b780f206de0db81fd841e25d20dbc807036f1ff40dbc9df0a95061e5c9818788fa) (ReplayFast.packedGroup 6 0x7560048b7e81bb046406ec1a5039502f61098b8480bf2e5c02fcb7100bd00be012802f84262e32010c04f00430464010cb8b00430ab4010c20f00430e1c010cb830043243c010c1970043067c010c1d70043064c010c30300432df4010c0cd00432e1c010c22b004302f4010c2a900430984010c3970043015c010c7cf004300bc010c0cf0043065c010c19f0043075c010cb7d0043008406ec6d701bb078c06ec1bf01bb12fc06ec37d01bb2dfc06ec74301bb169406ec2c901bb24cc06ec90b01bb196c06ec58d01bb1dd406ec0dd03ab1cd41394027804e1b920c2cb83030b36ec0c241c59b8a07166e381c59b76071642080a8836f064c0dbc197036f067c0dbc22b036f01bc5c541af832e06be0cf81af832601ba0c3c7a7030f04ec15c41799c8605e600e8e4082d3018c37241639b8a37920b0cb8302c31b741864153973a054e5b3815385fa0a320a8ce8302a339740a8cdef02a32e140a8c01d02a30a240a8ce4102a336ec0a8c2e3048904ee00e87f081c7094c071c70b01c70594071c0e30f4504ae0048b7e82271e54089c79d022723ac786410d8426022a085cb7f021716d418f4101889e2dfa062c0cf018b165c062c2110b2102de1c780b78c5607da05ac1a5003501be0d2806f837e0812034c72900d32e1c034cb9700d327b4034c31d00d31b4c034c54d00d3077c034cacd00d304d4447402b834a05d2005c10d00172e5c005cb7f001726ac005c7290017002c015c02b00d30c9c034c1db00d3194c034c4e100d30314034c3cd00d3042c034c3c900d329b4034cb9300d304a4034cb9700d32dfc034c9ab00d30abc034cb8700d300bc034cb7d00d3194c034c0cf00d3239c034cb9f00d329b4034cb9300d30f74034c06900df03e4037c1a500df25345c54069804e01a65338069890201a62668069876e01a61128069895601a637280698ea201a63b3871a80170434005cb9700172dfc005c9ab0017099c005c71d00171c7c005c06f0017084c005c00b00d30524034c00300d32e1c034c00900d32b34034c1df001f03842f9400b80de002e588800ba062002e57e800b96fe002e2d7800b8e3e002e38e800b8e42002e086800b972e002e4d5800b80b6002e75e800b805e002e5be800b9a2e002e133800b94c2002e52c800b90fe002e013800b9fa2002e536800b9726002e533800ba026002e6f7800b8202002e001800b8016003e0d2800f9c86003e821800f87ba003e5c5800f9d0a003e0da800f9712003e72d800f8a6a003e034800f852e003e4a6800f973e003e049800f918a003e417800f8d5e003e00786b480d306d4034cb8900d31ca4034c65900d3059c034cb7f00d32e5c034c0b700d30cf4034cad700d31414034c50300d301a405ac24b0f5101a65cb8069819e01a6099806980d202d612d80b587de02d65cf80b5882e02d6294857080df1c7c037c71d00df0434037cb9700df2dfc037c9ab00df1ca4037c65900df29b4037cb9300df00bc037cb7d00df099c037c22100df000c037c14900df0694037c12d00df084c037c3dd00df2e2c037c06f016b033c05ac14f016b04cc05ac069016b0fbc05acb9f016b14a405ac2b3016b15c405ac0b5081901be5bf806f8b5e01be38f806f8e3a01be390806f82ce01be530806f94da01be52c806f94ce01be076806f8be601be09d806f879a01be364806f82d201be03782ee821b2e5c086c191021b2e541d3410196fe04064d58101970e040609681018daa04060048101855e04060a9854c816f0af405bc2b3016f0ab405bc66f128502d629480b5854e105a059cb85016706fc059c1a50501028603186e481172e340d04075837e01d60c880f880070874001c2130007000c03acb9700eb064403ac06300eb087403aca6100eb296403ac0750117086c045c6e501171b7c045c35d01170efc045c10d011703e4045c93301172dfc045cb97011726ac045c5e9011704ec40c400380ea000e10e800380c6000e5bf800394da000e5c9800394ce000e5ca800386b6000e24080038426000e1288003899a000e10d80038782000e37280038526000e1fd8003808e000e5be800385c2000e1ee8003862e000e03e8003876e000e0898003973e000e19f800387d2000e1f08003879e000e12a80038596000e0018069829e01a203aca6700eb29b403acb9300eb087403ac06300eb120403ac08d00eb056403ac1bf00eb2df403acb9500eb0d6c03ac2e100eb2dfc03ac07501170c5c045c07d01170f74045c08b01430c94050c21b014305dc050c3cf01431b94050c0c90245022e19d808b8226133203ac05d00eb01643724065853208f2031c02700c740cc031cb9d00c71c5c031c71900c71204031c06300cb298c032ca5d00cb0804032cb9300cb019403acb8900eb396c03acb7f00eb088403ac53500eb007c03acebd00eb1dac03ac07f00eb345c03ac37d00eb0ea403ac4e100eb2e5c03acfd100eb1fec03ac80500eb18bc03ac2af00eb0c7c03ac65300eb0c8403ac27b00eb390c03ac00500eb084403ac0c300eb2df403acdef00eb01e403acb8b00eb3a0c03ac1a500eb1d0403ac00f00eb410c03ac08b018d01965bf806580c601960138065973a0196100806583fe01965318065972601960038065844e019638a80658e2e019624080658442019625f806586fa01961d480658a3e)) (q (ReplayFast.packedGroup 6 0x2e1c045c1cd04c1013e027808a819b08bc10f40bf83a62dfa05ccb7f0173018c05cc1b909a1018e5c1806396fe018e1d680638db6134202ec0090595015e0cb805782f6015e0cd80578612081a016c1bf005900860d78021834a008611e80208093084c04540458daa04ea021c08d008706fc021c15900870c945be403d83560ac2010c1bf05a500561e78015823e0dfa003c007002b04345c240078116001e00a8007800e00865bf8021843600865c18021893e00861078021875600860318338800f2e4c003c00700430464010c015004304b4010c021007b2e5401ec35b007b084c01ec155007b2df401ec2e1007b2dfc01ec009042d001e003803d973a00f65bf803d971600f6058803d973e00f6294854a807716e401dc05d1725005e004806e800f005c003c08b000f2e2c003c021000f2e54003c0a5000f0054003cb97000f06a4003c0cd000f2df4003c0070077152c01dc52900772e7c01dc49f0077086c01dc02300772e0c01dcb97007706a401dc015007704b401dc0050077064c01dc1970077067c01dcb7f0077002401dc0b1007724bc01dc221007701bc01dc3410077153401dc5f30077194c01dc1dd00772b6401dc803007702fc01dc53d0381005e04580179716005e00a8017972e005e0d48017819a005e5be80178a96005e2948017973e005e2978017841e005e09680178042005e5ca801796fe005e00480178596005e04680178076005e5c9801785c2005e10d801786b6005e19a801680772e5c01dc3010077086c5c14017802a005e5c180178daa005e5cb80178352005e066801796fa005e5c58017855a005e09680178042005e5ca8017800a005e0c9801796fe005e18080178012005e05880178596005e5c9801780de005e046801789ca005e1708017859e005e14f801789e6005e278801784aa005e1368017802e00ee01e803b80ae00ee01d8043806e010e064804380ba010e137854c804b060c3f64015970e00560228015970a005600a8025817200965c58025834a00960d08025971a009606e8025832600960cb802596fe009601280438902010e23e804388fe010e5c980439706010e2da8043851e010e36d83f2804b2e1c012c045004b0684012cb8d004b0054012c021004b2e54012c043004b0e5c012cb85004b02e4012cb8b004b0694012c119004b0094024cb7d0093008c024c22f00930014024c20700930294024c8af00930954024c04901db0af4076c07f01db148c076c0b100f503761f4854480872e1c021c04500872e14021c0b900872e2c021c1a500870464021c0cf0087010c06ec15901bb2df406ecb9701bb06a441f40438086037205cc0150173068405ccb8d017306d405ccb7d0173086c05ccb8301732e5c05ccb7f017324bc1434015802a02e65c580b9817203b65cf845281732e7405ccb7f01632e5c058c9ab033902865c180a18dae028624680a18b4a0282037c1df00df05240764029970e00a61cb802984c200a60678029977600a619b81ca802b0054014cb9f00532e74014cb9700532d9c014c1bd005326ac5bf4015808a005600a8029970a00a65cb8029832e00a60c98029834a00a60cf8029851a00a6067825e802b2e1c00ac045002b055400acb7d002b2e1400ac06f002b1cfc00ac737002b3a0c00acb9d002b02c400ac17f002b2e0c00ac3c1002b2e1c00ac045002b068400acebd002b390c00acdef002b2e1400ac741002b00a400ace53002b0d6400ac67f002b193c00ac2ff002b1edc00ac2c7002b2e3400ac2bb002b055400acb7d002b05fc00acdbb002b0be400acde3002b0dbc00ace4f002b189c00ac65d002b131c00ac113002b2e0c00ac177002b063c00ac1a5002b05f400ad043002b083c00ad031002b2e7400ac021002b067c00ac193002b030c00ac197002b2e5c00acfd1002b06a400ac28d002b2dfc00acd17002b26ac00ac19d002b1b8c00ac3ad002b02e400ac64b002b2e4c00acf17002b1abc00acd03002b025400ac2e5002b061400ac1f5002b0dcc00ac655002b1aec00ac74f002b00540d1d01303472dc40d1c4170347068c394419d972e06765b381bc82b72e5c0adcb7109f905565c28155823205560128b7e81630114058cb8501630694058c19f0163064c058c19701631094058c0cf01630a345cb406f80de02c61ce854a80df2e1c037c04500df2e14037c1a500df0464037c19300df065c037c19f00df22cc037c06f0163098c058c0cf01630a345cb406f970e01be022806f970a01be107806f823201be0d2806f916601be0be806f8dbe01be0ac806f96fa01be5dd8396808b07ec022c213171900960d2815a8043022c010c021004b084c5c24021972e00860c98021832e00860cf8021804200965c68025804a011603780459716011620e80b0804306fc010c1970043067c010c1d70043064c010c19d00432e1c010c021008b0554022c2ad008b08ac022c06f008b06c4022c0ed008b0c0c022c2a5008b14a4022cb9f008b01145bf41b1819e06c60ce81b1970e06c60aa81b184560e5a0aac19702ab067c0aac19302ab01bc5c54021833a00865c38021837e00860cb8021833e00860eb8021804205565c5815581ba05560db81b080430674010cb9d00432e5c010c1b50043097c010cb7d0043033c010c02102a90676096819d832e06760cf819d833a) (q (ReplayFast.packedGroup 6 0x15e1d180578e52015e32c80579122015e5bf805784aa015e4fd80578806015e55f8057819a015e075832080672e2c019c1a500670144019ca670067007c019cb8d0035008e02a80239726008e00f8023971a008e5cf802380a2008e021802385aa008e0118033972a00ce0df8033803e00ce5c68033842600ce10d8033841e00ce0288033972e00ce103803382e600ce5c58033834a00ce059803384f200ce03a8033861e00ce52c80338db600ce0928033824e00ce4998033928200ce0738033906200ca011c47d0047007c011cb8d00472e7c011cb970047152c011c4530047112c011c0a500472e2c011c42d00470694011c5510047148c011c3a3004703a4011c00b0047006c011c25500472df4011cb890047126c011c22f0047008c02bc5971389015600f8055971a015610d8055841e02fa028cb8300a3007c028c21b1719010e00f80438962010e065804381ba010e00f8043971a010e5cb80439706010e0958043970a010e021805196ce01465cf8051853a014622880518c4201465c5805180362e22021c12b0087032c021c04300a3007c028cb8d00a32e5c028c05700a32e2c028c20f00a323f4028c45100a30b74028cb9f00a3014402ac055013b0274060c15f0183077c060c5e501830af4060c111018306cc060c3c906e1027600f809d971a0276065809d80ae02765c5809d85ba02762f2809d972e0276594809d93562dfa02ac01f00ab2e3402ac0cb00ab015c02acb8b00ab0b7402ac5e500ab2e5c02ac055013b2ca404ec9ab16fd0156103805581ba015600f8055971a01560218055819601560958055970a015602b805597160156107805591fa015616e8055857a01562f28055970601565c48055813a01560a4805588a201565cf8055972e015628a8055856a01564f2805593da0156060805580aa0416564810584ae041608882da80ab01541e140c1970a030636c80c18db60412028cb8300a32e24028c5e500a30af4028cb9f00a32e14028cb9700a307ac028c0510183241c060cb290183081c060c51501830ad4060c309018305b4060c9f7018327b4060cac9018306cc060c0c102130524084c09d020b0f0c082c055020b1c3427f40c1972e03060af80c1970a03065c180c18cb203060f780c1820a03060f280c1890a03060a586f2813b0d0c37940579706015e06e8057972e015e08f805780ae0276386809d8db613fa02bc0dd00af04ec02bc01f00af2e3402bc90500af2e7c02bc2dd00af0af402bc12b00af2e1402bcb8300af0d9402bc8fd00af001c02bc1a500af032c02bc04300af2e5c02bc057013b081c04ec0c1013b1cf404ec731013b2dfc04ec9ab013b08f404ec15f013b01bc04ec659013b1ca404ec6e3013b049404ec109013b27cc04e4029834a00a611b8029906200a2060cb8501831d54060c6df018308dc060c1590181047e06e811f8276047e00f811f971a047e16e811f857a047e095811f970a047e5c1811f86ca047e47e811f834a047e065811f8086047e5cb811f9706047e379811f82fa047e36d811f82be047e077811f8ea2047a09dc12b02772e1409dc1a502772e0c09dc0cb0277037409dc01f02772e3409dc01b171104ae00f88de823f035408fcb8b023f081c08fc053021f04543b740e996fe03a64d5827c8197007c065c0cb01d3276c5c240cb803e032e58b80cb8016032e2588b828183022c5be4043803e010e02180c1962e030625880c193b603065c180c180162e12021c0dd0087007c021cb8d00870074021cb970087010c060c45101830b74060cb9f01831794060cb6701832ca4060c92f16fd010e5c5804396fe010e0a1804381ba010e00f8043972e010e02180c196ce030634680c1973e03065c280c18962030631080c1970603065c480c18daa09aa021c00900872e5c021c9ab0087050c021c0dd0087007c021cb8d00870074021cb29008712c4021c15f00870ee4021cb830087276c021c2dd00870174021c65900871ca4021c1df0087083c021c3cb0087127c021c0cb00872e14021c1bf00870794021c1ed0087059c021c12500870304021c24300871fc4021cb9300872e54021c09d0087010c074c29701d32e24074c08901d30f3c074c6f9033103760d080dd972e037607480dd9716037606e810f96ce043e3c08b9e81bb0374087c1a1021f2e34087cb85021f043c08fc0ed023f2e1c08fc00916fd043e0d0810f971a043e5c3810f81d2043e5c5810f85ba043e3c0810f973e043e5cb810f959a043e087811f827e047e1e4811f840e0ad2087cb87021f2b34087c1a1021f03a4087cb8b021f23f4087cb89021f1e04087cb9f05b503a6074810f82562e1a074cb9701d32e1c074c0dd01d32e14074c0e9021f0684087cb8d021f03b4087cb13021f043c04cc12d01332dfc04cc2af01330bd404cc3130131043e5c6810f84362e0a076cb8701db04b4076c49f0da503a65c380e981d203b60048b7e81d32e1c074cb9701d30df4074c0dd01d32e14074c12d01d303b4074cb8301d31b54074c16b01d31534074cb0d01d32c44074cacd01d31ec4074c11f01d32e4c074cb7f01d3083c074c16101d30bd4074c10f01d303c4074cb7d01d32e54074c08d01d31ca4074c2e101d30d6c074411f9706047e1808b9681db068429540dd972e037634680dd80b603761098b8c8117) (ReplayFast.packedGroup 6 0x1ec400fc1c9003f030c00fc1cf003f074400fcefd003f1d8400fcf09003f1a3400fc01f00f73c8c03dcb8500f737bc03dc2e300f71d3c03dc2f11fa101b6173806d890201b6584806d883601b60c6806d970a002a034c06900db1204036c71d00db03cc0a34069939601a65c2806987ba10a2031c05700c72e74031cb7f00c70024031c4ff00c726ac031c4f900c70e6c031c94d00c72e2c031c14300c7061c031c28d00c71b54031c71d00c72b3402dc9cb1709015e02b805b82e62e2a02bc04f00af003c02bc2cf00af13ac02bcb8900af2dfc02bc00900af050c02bc18700af1b5402bc90f170901560278ebc808b013c5c64043800e010e2138b7e805b2e0c016c1a1005b086c5c6401fa062007e5ce801f96e2007e5b3829080230be4008c5850023394c008c6250023189c008ce5d0023393c008c53300230dbc008cdab02c5003e008800f972e003e007801f96ce007e016801f970a007e005801f9706007e02d801f84362e32008c01f00230044021cb970087003c021cb670087010c022c0d916fd010e007804381622dfa00fc3e90a890046008801f87d21512008c05500232e0c008c011003f13445c94011803e0046022801196fa004602a8011970600465c380118116004611b8011805a00465c2801180de00465cb8011801e00465b3801196fe004627f8011935600462d780118b3e004639480118cb20046094801182ce00464fb80118022010e11580439716010e0d280438406010e3d1804390fa141a008cb970023003c008cb6700232dfc008c9ab00231ca4008c02d00232e14008c06f0023007c008c04500232df4008c05500232e0c008c5f300230f34008c297002327dc008c6590023059c008c4ff00231344008cb870023022c008c2370023010c008cb8900232b7c008cb29002306b4008c05700231d34008c8c9002317dc008cb8b00230794008c0ff00231c8c008c54b002307a4008c52f0021015e5bf80578b5e015e5c280578e26015e38680578dea015e24280578476015e07e877480ab2e5c02ac00f00ab2d9c02ac05b00ab086c5c64045972e0116007804596ce0116022805581d22e0a022c05b008b086c5c64043805a010e5c2804380de010e5cb8043801e010e5b3804380b6010e5c68043808a010e02a8043822a010e3ae80439716010e021805796fa015e10d8057972e015e0748b828087007c021cb8700872e5c021c00f00872d9c021c05b0087152c021c52f00871514021c087008700b4021cb85008706d4021cb8900870e1c021cb8300871bcc021c0af00872e54021c0a50087010c02bc0bf172501560168055970a01560228055803e01565c38055972e015617a805581de0156046805582b201563af805596fa015602a805791ce015e05f8057803e015e5be80578116015e5ca8057970e015e5c9805788fa015e1ad8057864a015e17080578a26015e028805787c2015e03e802280ab00b402acb8500ab03bc02ac15900ab2df402ac75f00ab023402acb9700ab0bd402acb9500ab011402ac00f00ab2d9c02ac05b00ab2e3402acb7f00ab26ac02ac61b00ab086c02ac05100ab2e0c02ac0bf00ab032402ac31100ab2e4c02ac3a300ab03dc11840458ece01163b180ee80472df4011c255004703240484011972600461198011846a004612a801187460046008802280872e1c021c08b008701b4021c079008708cc07d4023804609b200fc055003f010c00fc02d003f2e1400fcb97003f04b400fc2f5003f2e5400fc3e7003f2e5c00fc00f003f2d9c00fc05b003f2e3400fc21b003f007c5c14043972e010e007804396ce010e021804580aa01160de8045805a01165c28045825a011617a8045972a011602d8045971a011600e8045874e0116037804581de011639480458c360116046804593da01160288045843601165c18045808a015e59480578112015e09a80578772015e56f805784ae015e14b805785aa0a0a02acb9700ab26ac5bf4051972a01461508051879e027a024c7010093069c5d1402d972e00b6007802d96ce00b602d802d84262e32011cb93004711dc011c2df00470d7c011c0830635007e5cb801f96ce007e05e801f8652007e0968068801f2e5c007c00f003f2e1400fc68d003f016c487400f801e007e1f48544801f2e5c007c00f003f26ac5bf400f803e003e5c3800f8046003e096800f96fe003e110800f802e003e02e800f8012003e586800f959a003a011c01f00472e1c011cb83004704b4011cb9700472dfc011c145004726ac011c1b90047005c011c05d004717cc011c0ed00472c34011cacd01c1007e00f8023971a008e011802d84362e0a011c023005b00b4024cb170093007c024cb8d00930124028c0b5171501264a68b9e806704b4019c6d5082100b658b802d973e00b6144802d970600b6107802d907a00b6016803380c62e4a016c20f005b2e7c016cb89005b13ac016c01f005b2e34016c2bb005b2e5c016c47d005b0d8c016c523005b03a4016cb7d005b0f74016c07b005b022c016c49f137d008e00f8023971a008e5cf80238086008e5cb802380a2008e02a80239726008e011802d8f2600b616a802d8a9600b6293802d8a5200b65c5802d834a00b6024802d805a00ce5ca803388fa00ce2628033814a00ce01980579712015e27580578a46015e2b7805786fa)))) (q (q (ReplayFast.packedGroup 6 0x35c19d40318c7200c65cf80318a9a00c63fa8031873200c6103803183be00c622a8031807e00c60728031877600c636384cc80332dfc00ccb890033003c00cc2cf00330ee400ccb9f0033002400ccb6b003324bc00cc5f30033194c00cc39b003318f400cc0f50033004c00cc02f00330e9c00ccab50033077c00cc0e500330064103402f801200be01e805c80332e7c00cc2150033144400cc9f30bed00460968011809e00464878b8480030004008c12d002300bc5c2400196fe00060f08001800200463bf804480032e4c000cb7f00030024000c01f00032e7c000c00f00030b3c000c3950003194c000c047000300c4000c1ab00030174000c05700033904000c5f30003077c000c0e500030234000c297000305ec000c195000316bc000c59f000313cc000c4f100030ee4000d0330003345c000c6d500030884000c54d00032b44000c8370003200c000c05500030d64000ce5d00031e34000c64f0003024c000d04300031abc000cb7d00032e4c000c2f500032e54000c2e10003077c000c1370003041c000c2c70003040c000cb9f00032314000cf170003081c000c54b00031514000cfd100031154000c08700030054000c3bb0003010c000c25500030704000c33b00030254000c0190003191c000c0bb00030b94000c1c50003019c000c50500030604000c17100030bcc000cde5000337bc000cdbb00030dbc000c0110003180c000ce4f00031974000c7cd00031864000c4c70003392c000c6570003044c000c60d00031aec000c65500030504000c74f0003000402dc2d900b73d0402dc05b00c7140c031c38300c7059477e405b973e016e22a805b96d6016e55f805b958a016e394805b82ba1dda02bc08d00af0a5c02bcb7d00af13cc02bc4f100af007402bc27100af1b2402bc45500af243402bc2e900af0eec02bcb9500af0cec02bc4d700af005402bc17700af09b402bc0bb0a9500c6022803196fe00c61ca803196fa00c600480318be600c65c98031803e00c60078031973e00c6018805784e2015e02b805b8792016e2a2805b8a96016e1f4805b810e016e447805b8e86016e5b5805b8776016e3bf805b8626016e04c805b8752023a02bc00900af046c02bc0d103bd00c65bf8031801200c62f98031800e00c6018805784ae015e08d80578732077a018cb7f006300c402bc05d00af0fa42a24031872a00c65be8031972600c604680318062015e1f4805783220c92018c04500630154018c08d0063003c018d0330063007c018c09300632e4c018cb7f00632e7c018c39500632df4018c0090063025c018d04300631abc018c5f30063073c018cefd006318d4018ce4100630d64018cd170063001c018c10100631e94018c2c700631ea4018ce5d0063194c018c5af0063167c018c2cf006313cc018cf170063077c018c0e5006300c402bcb6b00af404c02bc31300af1dac02bc3a900af1d0c02bc10300af0eec02bc21b00af025402bc4cd00af084c02bcdbb00af0b9402bc1c500af1b1c02bc49f00af2e1402bcdef00af0be402bcde500af402c02bc54d00af0bd402bc01100af0dbc02bc6b500af20dc02bcb9500af0c9402bc62900af197402bce4f00af0f3c02bc64f00af131c02bc61900af095402bc79700af3c3402bc01900af3c9c02bc06707fd00c61dc8031973e00c651180318a9600c61ce8031897a00c609783ea803f00c400f4039973a00e627582ce8063050c018c94d1715007e02a801f803e00c65bf8031801200c65c9803180ae00c65ce8031935600c62f9803189fe00c668b80319e2e00c64a68031971600c6741803184ea00c63db8031858e00c602d803182f200c65658031959a00c600e803186b200c601c8031865600c66d580318062018e5c480639cba018e003806380f6018e3c680638202018e2ca80638c9e018e04a80638f62018e0e48063838a018e054806381e2018e0e7806383a2018e6f280638312018e77e8063869e018e72a80639c9e018e3cb80638c4a018e30c80638cba018e32b8063898e018e35d80638282018e2a28063973a018e4d580638012018e1f4806383be018e031806996121ca2031c05500c72e2c031c83100c7375c031cb9d00c72b34031c7b100c7030c031d04300c726ac031d03100c70024031c15300c71d84031c23f00c7031c031c68d00c705447e8405b929a016e5c5805b80b6018e2a5806380c6151202dc6d500b71c7402d4063808a018e2928063973a018e4d580638012018e0c380638fe2018e5c480638112018e15d8063841e018e031806982ae1bba031c04500c72e24031c2bb00c7149c031c48100c7299c031c24d00c70bd4031cb9500c70d6c031c3e100c71334031c5510505007e00f8063929a2e2a00fc055003f2e4c00fc057003f018c00fcb89003f01ec00fc007003f397400fcb7f003f002400fcb9d003f26ac00fc5f3003f03a400fcb7d003f13fc00fcd17003f09d400fc143003f1edc00fc2c7003f01a400fc179003f2b3400fc01d003f040400fc095003f0b9400fc1c5003f0bcc00fcde5003f062400fc34f003f395400fce4f003f189400fc619003f01b400fc94d003f0dd400fc595003f3a0c00fc4c7003f21d400f407b893e011200fc055003f3a0c00fc359003f1e3400fc64f003f044c00fc143003f2e7400fc9ab003f002400fcf17003f) (ReplayFast.packedGroup 6 0x152a01ccb9700731b3c01cc085007304e401ccb9f007300e4021c10b171101065cb8041804a01060048041970e0106098804196fa01060678041802a010617b804182ee01060118041834a01061d3804181f2010641580419072010602080439726010e39f80438e6e010e107803480830b3c020c99700830d6c020c3b900831334020c41700830bac01f4035803a00d60048035970600d65c380358db600d62da80358d9e1b8a012c1a5004b0bd4012c279004b0e9c5ca401d83720076012801d972e007600e8035834a00d617a8035972a00d61f08544804b2e5c012c01d004b0694012c2f5004b2e54012c3a7004b0074012c06f004b008c012c831004b009401ac02f005900965cb802585a2009600e8025834a009617a802584f2009604680258066009601180258ea20096155802596fa00965ca8025804a00d6021803581a600d602d807e80672e54019c2a100670144019c52700670eec4b04025803a00960d28025855600965be802582fe00960118025804a00ce019803584c200d600b802c80672e24019c22f00672e24019c22d00670afc019c3b300670954019c05b00fd007604c8b8480271514009c37d00270fa4009c1750027004c00ecb9f003b0074019c0630105008e0118033812600ce5cb803380022e0a012c0670049008e019802382fa008e0d28023841e008e0f880238dbe008e0458023970e008e103802382b2008e5be80239776008e1cb8023846e008e3b68023823a008e0908023822e008e09280238232008e0bf80239706008e0f6802383ca008e046802384d2008e5ca802380a6008e04b802380ae008e01a80238a8a008e2a5802387c2008e0438023972e008e05380238082008e1888023811e008e01180498b6a026a020cb830083025c020c07f00831204020c6f300830104024cb9f009301b4024c08300f101065cb804190f2010622a80419712010603d8041859e010628e8041972601060268041926a0106024827e8067022c019c0530067025c019c03500671094019c26100670354019c0410067152c019c39d006700cc039c54500e701dc039c08700e70954039c07f00e701cc048cb89012301ec048c2cf01231474048c04d012309fc048c1bb0123020c5c140738a8a01ce043807384aa01ce43c8073973e01ce292807380f201ce039802c8117022c048c26101230a6c2a5408b970e022e0d2808b841e022e0be808b83e2022e36f808b82b2022e5be808b9776022e1cb808b8536152a029c05301170a542a54053813e014e0d2805380a6015e5c38057834a015e02b808b840e022e123808b8066022e1978b7c80af0fa42a24033821e1d5200ec06300ad005e00e80178066005e418801680bb266402ecadd001d015e0048057859e015e5c9805783ce2e5a022c0b3008b2e4c022c05d008b0244022c04500af022402bcb8300af022c02bcb8900af2dfc02bc5b500af02d402bc17d00af1b6c02bc26100af08cc02bc05701570df432940578ed6015e05580578902015e02b80b792d6076205ac0b3016b2e4c05ac089016b2e0c05acb7f016b16d405ac20f011d02165cb808593520212059c08901672e0c059c09101670174059c99701671dac059c07f01670df4059c069016709ec059cb7d01670154059c5310a9501760df805d825a01765cb805d96fe01760c8805c808b007c5c3401b80360112058c213008902be0b780448153039c022404f809e12c2052c3f30089027e15e8044813b084c02240998416011204bc04f05b9025610980448127086c02240918122024e5cb80938116024e5c480938126025656f8095812a025e007809793562dfa04ac089012b2e0c04ac0910015024e5cf894c81232e5c048cb67012325345cf408f9706023e0b486e28117022c047c20f011f0224047cb7f011f0284047cb7d0369009e5c18027804e1b8a045c12d011706fc045cb9701170644045c05d16fd022610d804480b32e4c02cc0590113034c044c2e100f901e6036851c80e701cc03cc37d00f3020c03cc06d00f301e4044c08901170a1c5be4089970e022606480898472022600a826c81072e1c041c20f01070df4041c2cf0107147c041cb9301071204041c1c701072dfc041c5b50107194c041c6db0dc5003e007876080f713cc5ce407989ce2e72036c4e9173901a61d48b9c80cf11e45ce406389d62e7202dc47f1739015e2388b9c80ab01e45c3404792462e72021c26b048100f62d7828a805f2e1c017c009005d00c65c9803182f600c60e78031816e00c649a86d0805f04b4017c6d50a99007e5cb801f800200b200cc00f0033180400ccac90b3100560c7842480232afc32c40018602000600f8001973e00060008011802200560968015821a2e12008cb9d00232d9c008c04500232dfc008c00900232e74008c9ab002317cc008c54500230fa4008c05d0023077c008c0e100232b34008c0bd0023002c3004001808a000600f800196fe00060048001972600060078001859e00061dc8001800200465c480118022005600c801586260056497801580fe00563b580158be600561ca80158ca6005621a80158752005631e8015808e00562d78015805e00560468015802a00c624f8030802b011400acb7d002b2e4c00ac271002b093400ac2f5002b2e5400ac325002b0b8400ac35b002b10b400ac015007b)) (q (ReplayFast.packedGroup 6 0x2df4004c18f08e5001e0038009812a2e12003c225000f024c05040038006001e5be80078162001e5c28007809e001e10780a08007000c003c0b1000f2e14003c1a5000f0034003cb87000f0014003c02d000f1e4c003ca67000f0044003cb97000f017c003c9ab000f2dc4003cb95000f00ac003c15b000f2244003c129000f1ca4003c659000f2afc003c94f000f088c003c08d000f00cc003c00700130024009c48300b100265c28009834a00263bb8009935600260078009838600260138009803200262cf800984ae00264f387a2800f0034003cb87000f2e5c003c02d000f0044003c17d000f1b6c0094003972e000e01680038162000e5c28003834a000e00280038006001e0df8007800e002652c80ae800f02c4003cb85000f0694003c003000f01d4003c127000f00b4003c03d000f0084003c1bf000f005c003c00d000f2e1c003c009000f05fc003c17d000f0014003c9ab000f083c003c0a5000f02a4003c0af000f1bcc003c59f000f192c003c731000f2b8c003c2490e21000e00b8003829e000e0068003970e000e004800382ee000e0be8003800a000e0588003970a000e0d28003972a000e1ad8003874e000e0038003811a000e07c80038412000e14c8003802a000e0168003899a000e11280038886000e20b80038006006e02e8b9e802b2e5400ac35b002b00b400ac1a5002b2e1c00ac481002b11ac00ac26d002b0ecc00ac01500370cfc00dc3e10037006c00ec02f1711005619980158176153a003c00d000f2e1c003cb95000f0e9c003c35b000f0b84003c017000f0024003c17f000f05dc003c17d000f0014003c9ab000f00b4003c0b1000f2e14003c1a5000f00cc003c33b000f0cd4003c20f000f0eb4003c027000f00ec003c015000f1204003c01b000f2e24003c007003b01940174017801a005e5c380178012005e0bf801782ee005e0be8017800a005e0588017970a005e0d2801785ea005e0128017972a005e046801785c2005e1ad80178676005e1078017875a005e01380178076005e00a801788d6005e13680178176152a00ac18b099900260588009970a00260d2800985ee002617a80098012004e00280139356004e01680138162004e5c28013834a004e00680138596004e17a8013811a004e01980138026005609184fe80270694009c2f500272e54009c35b00270b2c009c08d00270b84009c33b0027091c009c02d00272e1c009c0c9002713fc009c4d1002700ec009c037002701f4009c46b00270984009c06b002709b4009c0bb0a9500461f48544801b00b4006c001172d00261d38b94800b0014004c09d1709001600e8005970600160088005811a00160ac8005837e00165be8005972a00160048005874e00160158005800a0036009800d8046003600b800d801a0056167801585c200564cb801581e600561ad8015866a005603f8015899a005619d80158472005605680da801b0074006cb83001b2e5c006c011001b06fc006cb95001b0e9c006c013001b008c006c017001b1d64006c751001b1d2c006c75b001b1cfc006c731001b1cdc006c02b001b0564006cb7d001b07b4006c1a5001b2e4c006c9a9001b16d4006c6cf001b0184006c6f3001b2e24006c007001b06d4006c015001b01bc006c125001b20e4006c82b001b00a4006c257001b196c006c0e3001b037c006c8b7001b00340a6402f819200be03882548053001c014cb93005326a4014c0310cb5005600880158046005639f80158e96005639b803480272e1c00f4009802200260468009837e00265ca8009874e00260158009800a002600e8009970600263c9800982b200265be80098046002639b80098e7e00263a8800991ca0026004801380de004e4188013805e004e00b8013802a004e009802984aa00a6064802980720e5a009c01d00272e0c009c02300272e5c009c011002706fc009cb9500270e9c009c009002701bc009c839002720ac009c12500270464009c79300271d44009c73700271cfc009c8e500271bcc009c1ed00270794009c1a5002700a4009c2cf00271474009cb9300270204009c9490027004c5c44029877200a6036802980f600a65cf8029807e00a61828b8880130074004cb830013008c004c73700131cfc004c8e500130044004c75100130234004c1bf00132e54004c3a7001300ac004c00500131e4c004c1590013033c004c00900530a8c014cb87005300a4020c015008300e4020c25500830a64020c23d0083001c020cb890083028c020c6e300832e4c020c64b00830b3c020c3b9008301b4020c4190ac500165cb8005972a00161d38005800a0106053803280732df401cc04b0073028c01cc6e300732e4c01cc03b06d900561f0854480232e5c008c01d00232e0c008c02500230694008c1f3002304cc008c0a700230054008cb9500230e9c008c04100231e4c008c0c500232af40084015972e005600e8015970600560128015801200565c380158046005639f80158e62005639e80158e6e0056098801596fa005617b801582ee00560678015802a00e61518039834a00e60f98039847a00e614c8039826600e60538039832200e603a8039807a00e62268039824a00e62f48039840600e601c80439726010e4cb80438432010e3b580439712010e0348043845e010e023804384aa010e13680438a5a) (q (ReplayFast.packedGroup 3 0x224003cb83000f16d4003c301000f2e1c003c09d000f2e14003c00700131b6c004c20f011d001e04480079706001e4d480078b6a194a002c089000b2e0c002cb97000b0004002c005000f0224003cb83000f001c004c00b001302745c240078006001e5c58007972e001e5b38007973e2532002cb97000b000c002cb8b000b0014003cb67000f2e7c4a64005972e00164d58005811200165c18005801e0016002800781d22df2002c003000b2e2c002c1b5000b2e24002cadf000b25345cf4003800600165c3801e8007083c001c005000700b4001c003000f2e4c05c40038006001e0068b868007000c003c0070013) (ReplayFast.packedGroup 2 0x16fe00060018001971600060448001970600060028001800e00065c98001813a00065c28001808a00065ca8001972e000600080098012002e253800b80d2002e005800d96fa003609e805480170024005c37d00170224005c287170500260028009800e00265c98009932e1daa003cb97000f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010000010000000120121001000000001102000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010000010000000120121001000000001102000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010000010000000120121001000000001102000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 49, 56, 60, 96, 108, 113, 116, 125, 128, 160, 184, 252] 0x1000000000000000010000010000000120121001000000001102000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 24 ≠ false
    have hv : Q7.OrbitH7.ext p d 24 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
