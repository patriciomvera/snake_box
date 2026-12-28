import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb956b236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13a8c4)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xba15426845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e41a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13ee76282)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x120890)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x133e604be)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5a8b3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11562326a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x87)) (.fork (leaf 0x1722844c889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x11e88c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12be50278)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d22c454889) (leaf 0x2b7))) (.fork (.fork (leaf 0xd219422825) (leaf 0x110619430)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdedb624c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x145683286)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1121a1) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd159b244)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1408d0)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb155b2b4)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11c63126e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe9dcc252)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x1478de)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf55e3258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11d80a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13b8c6)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xde1ac33863)) (.fork (leaf 0x15229c52889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10de14266)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdbdb035e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14267d284)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x102dfe260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x136e664ca)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c668cb)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11862926c)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x14224447889) (leaf 0x14d693524)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3945a8a5)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x147e88288)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x108e0a264)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13be70280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x139842)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x19e14427847) (leaf 0xeddd4254)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 3 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbc5712e0)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x125e44274)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12581a)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x14167b284)) (leaf 0x1e23bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1308b0)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x134e624c2)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x116e2626c)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x14c691520)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12de54278)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19623445883) (leaf 0x146685286)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x106e06262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd2d9e33a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13ae6e280)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb355f2bc)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e635270)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x12a824)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1546a128e)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023c460881)) (.fork (leaf 0x1b22644b889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf75e725a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc05792f0)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x129e4c276)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x134838)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdcdb2362)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x143856)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xcf597242)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x137e684ce)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c728e3)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11a62d26e)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14fe9828c)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfedf625e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xc758730c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x10a16f) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1622bc568ab)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11462126a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe35bf24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b452825) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x109e0c416)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd65a5348)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13d673282)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12263d272)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12b826)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x111195) (leaf 0x1498e2)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(bitC h 9 1 2 (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xba56d236)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1338b6)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd95ab248)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1428d4)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1005f93f0)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1346614c0)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13683c)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x128820)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14be9051e)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x4f01e)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfadee25c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc357f23c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12ce52278)) (leaf 0x1d239471865)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c4f897)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x110e1a432)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdf5b736c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x145e84286)) (leaf 0x1f63d4798d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbe16c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xd1d9c336)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13a66d280)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb255d2b8)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1388c0)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xeadce252)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x15369f28e)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023f478881)) (.fork (leaf 0x1422644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12d82a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbf57723a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x128e4a276)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10e615266)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdc5b1360)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x142e7e284)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4c821) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1035ff260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xce595242)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13783e)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1468dc)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de39c578a7)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x148689510)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10960b414)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd5da4246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x141852)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x12163b272)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x19e17c27847) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x16a25449815) (leaf 0x157ea8290)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbd5732e4)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x126e46274)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10d613266)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdb5af24a)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x141e7c284)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15222414809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1025fd260)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13666527e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c678c7)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11762744c)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14ce92522)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x6a054)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfbdf03de)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xc4d82302)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12f65727a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x144858)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x132834)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13b66f280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb4561234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11f637270)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xecdd2254)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x1488e0)) (leaf 0x1ee3cc6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc157b2f4)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13c848)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22a452889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10fe18268)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdd5b3364)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x144e82286)) (leaf 0x2023c4778e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x131832)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x122894)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1386694d0)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11b62f26e)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1298a2)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x16228448889) (leaf 0x150e9a28c)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xff5f725e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc8589310)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13365f4bc)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x114e2226a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x14968b514)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10a60d418)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x124898)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13de744e6)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb8569236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12363f272)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf05d9256)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x15a6ad292)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14a864))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb9d6c236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x124e42274)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd8daa248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x13f677282)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x12620c09803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xffdf83ee)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13466127c)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x115623444)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe45c1380)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1458da)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x4e01c)) (.fork (leaf 0x1b22844c889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12e82c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc2d7e23c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12c651278)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d22e454889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x110e1a268)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdf5b724c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x145683504)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba16c0e81b)) (.fork (leaf 0x15629c51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd1d9c244)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x139e6c280)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb1d5c2b6)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x138840)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x152e9e28e)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023fc78881)) (.fork (leaf 0x13225c4a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf5de4258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11d88a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x128649276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xee1cc33863)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10de14426)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcdd94242)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b8d3)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118e2a26c)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe75c7250)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14685c)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfcdf23e2)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xc658523e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x130e5a27a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x17e2dc578a7)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe25bd24e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0x10915f) (leaf 0x10960b264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13be704de)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1398c2)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee5d5254)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf3de0258)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbcd722e2)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x126645274)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ce12422)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12589a)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b4f4)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1322240c809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x101dfc260)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f84e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c678c7)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762726c)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14ce9228a)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf025c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0xc4581300)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13d84a)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x111e1c268)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x146685508)) (leaf 0x1f63dc798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x107607262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x123816)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e4da)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x11a804)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12a8a4)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x148860)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf7de825a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc0d7a2f2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12a64d276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a452889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1348b8)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x144681286)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c48821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x103e003fe)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x122814)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13866927e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc728e3)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ae2e26e)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x129822)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15069928c)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2844f89b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xc7d8830e)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13365f27c)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x17a2ec568ab)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x114621440)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10a60d264)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x124818)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13de74282)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb7d68236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122e3e272)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12b8a6)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x159eac292)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 4 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbbd702de)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643484)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10c611266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd9dac248)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x130830)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x134e6227c)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63cc5d8b3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1368bc)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1288a0)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x5a034)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xfb5ef25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc357f2fc)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12d653278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11161b268)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdfdb824c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x13623445883) (leaf 0x145e84506)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13a66d4d8)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11de34270)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xeb5cf252)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x13625449883) (leaf 0x153ea028e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023e478881)) (.fork (leaf 0x1722644b889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12d8aa)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbfd782ee)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12964b276)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a453889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10e615428)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdcdb224a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa)) (leaf 0x1de39c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f891) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff3fc)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xced96242)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63cc6d8d3)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1378be)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe7dc8250)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14f69728c)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xc758723e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13e84c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee39c5b8a7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x113e2043e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x109e0c264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd5da4346)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1418d2)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x121e3c272)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xeedd63aa)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3283504e09812a24842014) (leaf 0x149862)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf4de2258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbdd742e6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13b846)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10d613424)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdbdb024a)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1025fd3f8)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e6627e)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x117e2826c)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14d69328a)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x72064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x11f80e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da394568a5)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13583a)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12781e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x1448d8)) (leaf 0x1ee3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1328b4)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd45a1246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13b66f4dc)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb4d62234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11fe38270)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1566a5290)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7)) (.fork (leaf 0x1b22644a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11e80c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13c8c8)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722c454889) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x110619268)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12689c)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x144e82502)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x140850)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11be3026e)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe95cb252)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14785e)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be27c4d897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xff5f73ec)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x120810)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x114e22442)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c288)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10ae0e264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd7da8248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x13e675282)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb8d6a236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a844)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x15aeae292)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128e1418289072e20ca250c2b9084617fc331449f80c620b202bc82f05520ac402b82d9056912761dc84ff098d126e35381fb0d5912663f58564892f0afc294846b08c9125607c82c88927121c27744918c121a9a247c7ff0f9a1e144064473801220143c787e11021118e41987cb0fb210da22ec57d0845115e2dc85bb107d113632f88cd0cc510ee3e88228886f20cc3e188d70f7d109638d871d04f5108e337866905711086415815b0246062220fc21504221a9c20ec7e71065106e1dc866f0ca91066145841786ea0d2a20ac21b043a09e2209c4870e3a1192207c4f9116a13ca1ffc0c901960ad21fbc2890e3220ba1f7c25510450d8e1b1854687db0e541f5c213041e09e21f4c219042e09e21f3cc9b19550e061c08afc87cb0e0457d43e187022be21efc38115ed0f761c08af4817302e450943db817228421ecc0b9141d0f5e05c8a0c87ab02e45054335866a28121e9c33514050f4619a8a00879f0cd44ff43b1866a27f219bc33713cd0ebe19b89e4875b0cdc4f143ab866e27821d4c33713bd0e9e1bf8984874b0dfc4c143a386fe26021d0c37f12fd0e7e19e896286930d244a9439d869225421bbc37712890e0e1bb8942867324d41c18339124d0e6e1c18922873320741fb439790621f9c306874a872b093c120439389f2228c27b4039904600e404e4331864a0cc44188391890213da1c7c4fb08e213121c6c45708b220fa1c4c82f0bee1d743994385818220921c0caf100022bca1bdc9e908f227aa1a2c5730aea15dc2bc82b90d0a1a1c41f433f836e122c2b3433b80be017219bc9db057e277219ac9f913f6123217fc9e910da27aa17bca15095a285a05cca07058a2822055c9af015626c2005c00b138226bc4d882f700160df41bf89c1017225d44c289970016270c4cf89a885ef2624433898a817326c44d7896b10ba25b2005c38501720dfc4c3837d12f20dec4b4834912b20cd417f833706760cfc17b800b1952329c474400b801623da17bc2f712090cfe19f890e86770cec48e4337866e24b217fc2ff12790cd61a2894a81730dfc1be833d06920ddc4cd899d1312262c4c2897512ee25ac4b6896512a6251405c8339066a24944938921122a03ec48940b9926a24bc49880b907010e164cf89ac87070e0c48882bb12250e0e19a8914870310f4412437f92f60b0c4be437d867a0dec4b3433d86fa0dfc19e8339066a24dc49c8931124a249c490891501ea244a1bfc377128d0df61a4895486f70dec1bb834512910dee1a4895686ef24fc00189408693253415e894e868b0bfc19e893a85ff0cdc17f892a866f0cec19b891a86770cfc19d890c867f0cfc1a28ca7194a239a1a2c00b11e90cfe17b8902867b0bfc19c892885ff0cdc17f8918866f0cec19b890a86770cec19e8ca51946239219ec00b11e50cee17b890086730bfc19a891685ff0cdc17f8908866f0cdc19c8ca31942238a19cc00b11e10cde17b88fe866b0bfc4838335066e327c64e88de866f002c476433585ee23ea17fc2ff066a328464f88e0866b002c47742ff91fa0bde40f88f88017206c47540098012226c00542f58012226400542ef8012225c00542e38012225400542c7801222340054007801221fc0054005800a213c00342c5800a213400342c3800a212c0034003800a212400340018002211c00142bf8002211400142bd8002210c00142bb8002210400142b99042207441d42b5903e206c41c427b903a208441b42799036207c41a42778016206400442758016205c00442738016205400442718016204c004426f8ff6002a131c79f001508ee3ce800a844f1c2400542258e0e002a106c7030015082e31180068413188400342078c3e001a101c61d000d080630d800683ff186400341fb8c2a001a0fbc613000d07ce308800683e317b400141ef8bd2000a0f5c5e7000507a6251800683cf128400341e5893e001a0f1c49d000d078624c800683b7125c00341d1892a001a0e7c493000d072e24880068387118c00141bf884a001a0d8c423000d0686210800682ff107c003417d883a001a0bdc41b000d05e620c800682ef105c0034175882a001a0b9c413000d05c61f7800282df0fac001416d87d2000a0b0c3e7000505561f2800282970f84003413f87be001a098c3dd000d04be1ed8006825b0f64003412b87ae001a094c3d5000d046e1e98006822f0f440034107879e001a082c3b10005040e1d7800282030eb400140ff8756000a07ec3a9000503ee1d3800281eb0e9400140f3800e0e8c00240f1800e0e8400240ef800e0e7c00240e5800e0e7400240e3800e0e6c00240e1800e0e6400240dd80060e5c00040db80060e5400040d780060e4c00040d580060e4400040d380060e3c00040b180060e3400040ad8702002204ac37f0011024e19d800880e307ac002406f83d20012036c1e7000901ae0f2800480d30784002405b837e002202cc1070009015e082800480ab040c002405382020012028c0fd0009013e0388004809b01bc002404b80da0012020c05b000100a602a8004804f014c0024025809a0012011c04b000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xaae155882e85970b2c41842d385a620c2168c2d110610b3e167883088cb0afc23241c1800e0702399c733105d1cd639a882e8e6f1cdc41747c585ea20323dfc7bf10651f0e3e188328f83002440847bb8f7620ca2d6c5ad1055151e2a388268e5b1cb441745af8f8a20ca2d2c7c11065112e3de8832817f02fc41240bd817a20921a6c34d1065063e0c7882a83230644415418d831a20aa224c44910490fc615e83f08887110c412444788962092222c44510490eb62d7882a8747111c412438b8b4a20aa172c00907150b7e16f82e510790dde2808779098501ee1d6807b139e27444e389c5133e208c06889af136a268c1bb8989010e262a03dc3a3135e2064411899f13460ddc4c4807b131520d65d68707175d022e047808b04f120a652385031491208637986270cc5207e1438278903b00241c540c3818620921d9c2bb0c520f241d9439189f60e423eec7dd12650e8e1d189b88bcb1794638481b8bca31ba40cc3a313751f263e4895e8f571eac4b74817904e15dc2a5420596be08145b04815953215ec54d481386220ca413e8300901f209c2ba84710a9d1fee2e783bf09f11fd656b81b715a91fb65538a99153621f23f0cb5f0ce22d822eec23f10c6091a2e9c823013a217c04d44398b6a169a194c795065220c21f7c0f905a100e61f78823010a00e220bc1d510590fd63e687cb107d0e961fa882d1046094c04e439f882e20ca1bfc823014a214c050437d881a12620dbc5d3105606dc2ee8824867b20ac0cc818a866f05740ad827884d3099c1348825066b103422142ff891613ba166c235105902e64178283061e0aa2055c2cd106102a615d83b2812f120c2ba856880170bfc3f080b9066a0d244fb8337074a0e7c005833d06fa0dfc4eb89c513b226244cf80a9131227144ad8097104502a64b189770156262c4c489c7138a25ac4b680a908722092055c98512e6260c4cc89a9015626f21cfc39f1326267c4d343a5933e0e944d489bf001627623f0c2f714410bfe5198a310fc20bfc51147e1869227cc1e983db075f0bdc50f4349875e1f841d189bf06920e944d547e193aa0e8c4dc89af1362274c4e3886913890e8e1a4899f134d0dde19c898e86930ce41cf899486730e8c3f087ed06920ddc3ee83388fdb1f244b047e18f5625c23eec92f079a24c23eccae3000e2b9237fcb1d000a2c7a136c6ff104a2f7c1368be08dff2f7c37f8be08faf1f5c4178c430f0231023ebcc410626310a2f2c5e518da1e1c63545e58bca20ba3e9cc8b05ea32321d3cc93001232521d2c39f13320e9c3d5837d12e90e7e1d287d30f920e7a3e9c7ab12e51f264ad895d093e208a3dccb0f0c1e2c423dbc8270f9e11dc2a347b3891617242b647ab92d610444b647a9890213d23d1c6530cb20ee40f982b886c30d843d183528f4f15dc2ba84228a9b209c23b88270f9e16f42a647a18a9a209a3cfc4770a9915fe2c0857f0a7115162a288268b0b13bc0e784f28b0316042c284228f3b175c24284ee8f2f0c94181436186c21e1c417434f869e20ca3c7c8250862173c22147878fae209a3bec09104ce090a01ac3ff006a027a3b6c09104851dae184831510791d9e30686b08ec70c6408782fa831320ac0a78123035a06223a9c07910491d4616c82db05691d1e03e808104f11cee14b829504f10c2e1858317107905d6412844702ea110a39cc35f05060d52397c72f105d1ca635884df0d4d1c9e6128761184d1c8e07682ae8e3320ac0d981090319144e1a084b887ef0fdc17d45118a26144441f44b78d3612da384c62b04f517962f2882c8e0f1b0c35e82b88e0b1d8c3b3883e8deb1f9c0bc86b0805b00b441145df8dea177a381ca4d14c51c0637986de8ddb10042b546e78d62229435540c5818a2092372c82b095216ba369c28b0d8f0c9417c46a18f2e1a0a34fc60d0f26134a34cc28b0d130c9c17c46878d62229c357418b831620aa342c74f119a1d4a063c8250366031a30ac46d08c9177e2ef86148d070be444782fc8c270c943094331865e0cc2327c17302f61122171cc5505c6315a326c8790315192e41281ad018d137e0bc84de8c930a0c1a94647984a309c3b5876d0571191630687e70c15190e06388248183209442d80c08c6f1efc46387c48c6b090c444823e8c472e0c5ca462197d60b1c5f6461b98ee186a30fc88b06a11876141834c8b17162c640461b8b1631fa116c22d105918662538487092d185640288108bf3112444f844a82bf057c30a882683af075c2fc46178fd2120c3a546158aea15ba309c27d05f117e62fc882e83c313040f084be8b531f9c2d4461183ce078c25e460b8a761a9a2f6c52108c9160e3f98582845b08b4441822e8bd713f427b45e989fa140441f45e7984a0b7461345e598d60da463645e18f360be22e8c6651146198a2d4c60d0d4d164635f883e8b1731ec1778c7c8b0f122c3a545838916159229dc6950a7515f62d488c70b5d150e34684990fd6126c2b581d1057115060df82b88a7b20ac0a984b88a771a4c13d44f189de22e427845398cd619b441f452783620ae2282c4bf117212f2275c7db0fc620fa273c6050cb50abe1568883055d138635788d50d51137e10582b889a71974468865a89a312f432981e50845133e0c6882a899720c421283968973062441541f183e209ea25bc69904f5)) (q (ReplayFast.packedGroup 6 0x16c2483c27b11f602a2482c4830ad9240e2da8901895216c2470c35f11c123fe086868891fb1e4c17f48fb896a12cc13d45fb821e09e22f9c5f30bf61d3a47cc78d0a0213ca342c685106123de25884af04f523d60d881bf000d23ce1db80a88c030ae421186010cc923c641787370e6a17dc23a82b891df1cd4101872e873311d42a44063905a018c1cc48ed8e1e1c4413d48eb823a16d425683ac91d30c3c43948b7880215dc2b788b70ad5239e1b4835f0b4923963ae875f0571238e144827d051620bc3e7844a80c7018c41145ab836e06ac2d548e186d2112a439c2fb10e60c0a40fc285103d237e0e481c4919f00bc041810b0055055e0ac815704f105160e681c48287050c0a282b48f0f0d7c1aa43698f0e0da441748cd8e1a0fdc460c30f105d22f6018811f0055097612e882c91731c5438b827a909b1474413484b8e2a18143a74797905612a42da85ac891f0c3c13e879685eb1b8c17a85bb091d029641180a510b2027a424c0610141211e6038c1887bf2fec5eb83de908b2e245d1484397122e72420cb6516f50e761ce8b4e90772cec5a747d996762d523dcc7d90f7120e654f8ab4906f2a7c55d47f987622a223faca7315111f765398a8e86770cec5314035806a28fa3ebca27147d1f4e01a8a388f93289c51c46ff8bda21345e245ed8bca212c5da45e5887221245cf44398872211c5c5443987ba21145be43dd879e210c5b343cf873a1fd45a8439d88720e741e783dd160d10e637f8b3c873b10e41ce8841159910e621c883b156d10e61ea883915410f561d8883715150ec61d887dd14e90ec619d87d714c90cee17b83d5149d0bde01a83b1147501f615e801307d20cea01ac3a905ee28a200ec11d1056048421c401b803a006c41180790069017615e807d00be054402e43f989661c4415f848708de17b21c1c7f907f10ce619c89b507061f4c4e643a986720ea43e489b685c70b8c2f247ab8f561792429c2e310a522963d58852913730846194899984630c244bcc21186122566008c12911f3004608488d979e0f92445cba9178122265d58bbe91072ea45df488197062e5a43fcb5b16e121e65ae8b7090db2d745b9486987b22d1a1c0cac10701219e561838090c72a5c555485d952a2aaa42dca9715590f6e5358a7e8017002c52d43d38016296219cc3d3067226421e9c98d13490e9e64183a6875f320c644407b80f6290a1cdc07b1481002e03d800b14890d261cd8a2a80f7216c1d783db07a601ec1a489f490b70e6c5174857873628b21d3cc87074d162e63c858a8bcb31a42f2485398ce179240dcc651035213e631881a85c730fc17147ab987a0b8a389cc390f55188661b871287cb2f741f243e197b60f82136cbd90c4209b45f246218c422fc2426cbb110972e6c424cb87108f2de4422cb6310872d343fac6ff16710f6658683d887af2c2c1eb43d196120f423dccb05079d1bfe1ee87f50dfe2c0c3dc8b128dff1bfc59047f596562cb21c0cad307010eae56883aa87432b3c1d047d995960e721eec84107ba1f6456487f515b11f663ec8ae690832acc41dca9d10732a1c41bca710fbb29843ebca4b07ab28dc1d8c2f714490ea64e5838285ef1f4c17b83d5076227b44e483a885ef0bdc50c47d393661f264c689a08523248414843e7923e0a421d3c3e7074e1f4c64843a7874e32621f3c3e70f921f4c64747c9874e325a171c2e318a61f5c62442e385c631723d5c7ab18a21f5c62347ab85c6316a389c713189e1f5c622471385c631621f2c3e504da2fa21f2c62117e90f861f0826d17cd0f863108bf287bf0f7c1368be287bf18845f743d987b20f7c3dc8b1a87bf1bfc59443d996562cd21ebc3d707b21ee458c43d98dfe2c9a1ebcb2b16650f461e883d70f722c5a1ebc6ff16490f465958b30879f0f3c1e887b916290f4637f8b22879f2cac597438187020f3c3fa8ae0879f1f6457743ab87ca0eac3fa8ade87571f6457643a187c20e843fa8adc87431f64575439d87be0e743fa8ada873b1f64574439b87360f6403d89f107a10e6e17b8a1c87070e0c1eb83cf075627ba1c1c2f714350a461d087ab0f920e741c1839b0fb90a26148883105121c4c41747d198960ca462640f78e2e11bc294846481cf0afc08c80f701cd17be000862f0c0e17ba3d4c82b02260cf220bc4fb0f510ac63e7882f0fa2105c15847fd857a01cc033805c8c9320cc1af86488e4702440a781ad0246064a30ac2bf0c29177e41782db0e45002600485de894709f4251415f82a6057a19fc1ad067d1ef641987cf0e2a1ef2209c2bf0825106620c883286a30d44419435386a620ca060c0c10189193e3278824855f0abc41746198e3a18622bec57d10551d561a8883286970d2c41945e386a620ca164c2c91061152e2a588268a931524413454f8a9e209a003c0070bc508a6114882c8e9f00042f747318e6220ba3a6c74d10611d2e3aa88308e171d3c41842ef85de1ff2378c74b10610e1e17a83868143028441145ab8b5620aa2d3c5a71055109e161842688e71bc423941c5800207121f1c00307c50b1e163870a85530aa44174819857e039a115c22b105908c6118882c845f08bc41644a5858a1292408c2bd00b9026e04d8822814b0294411409d813a208a04fc09f1045028e051882280570aec015480d856220ba156c2ad105d) (q (ReplayFast.packedGroup 6 0x9ec45c8160947309ec2128609146f18ac3a747978f2e20aa519c1b70ad91ede3db8826946312a42624a2f88622092516c70d14571f9c3e34973886225cc41147978b921e5a075c82701d603a42a387cf105d1ede29287b6945310d425b4a278fc22da2512c253042a0902097c659025e081c15c404d813a013404f4a21905602144db443b8f9e10ec0ea882e943f123424580aa87470f2c1d14a1d819a033c41e4a1b80e20ad250cc30f105e11dc3c184be942f173c481461d90660d7c30e43a986720ea44ef89ae942b0fac49e4a13885a12c44f5c3c711e526ee3c984931376134a4b0c1d713de1d3a49bc78d0cda25a23e8c7d112c122363e889368f571f443d5425d84ba22321efc9eb04ba0f7a310c7d10c4109b612e826c90af0dec42b47b992be1ee21e8c95f07a10f5e4af83d690d3257c434439b86f60e6a1a4c37b069100d6148837b006901ee1bd807a88730a444af837b08722e721e7c37b12be0a441e7439d85220dec4af839c8ff30dec14887f887ab0dec14883d48bcb0a444af837b0bc90f76148837b12be0f745bd47d385220dec3e9433b86f60a4419d42f786f60a4417b43a986f60a441d4433986f60a4419c43b186f60a441d88a8e87b7002c1ed48a58fa22292171c7d105c5214e3e888528e271f44389489593d62252447c9eb111d0f8612e83e087cb09745e883e4942327ac5fe4a0f93d62ffa0ebc1d7105906ee1bc832304d606ec1724a0d84fa20c2505c123024a09e23cac79505f121460518851014128264128079018522be26388af0981281e197811f05f1281641985310fd61eea501c82d04a608b2500c70d11ca1cd24ffc82b023a06ac0c849fd984a1dc461349fb905606b403b818e93f30a441bd82f710521c0a4fbc3190226224617d889105f927d631886eb0dbd27ce1028b53166e2cfa4f8c567117e15924f7c6250c5209ea28fc51f104d27b63b082ed106127a62da882687a71bec375863480170dec1e989ed146a05244f4800a93db0e6c00541498292288a4f5cbf705122fe21bdc37b104d257e4af882c84bb097441149e9869201ea4b2c82b00ee06cc4b249e782260c9418249e5885e0f1447949e3864a0b224f0c19f07ce151a3b9c0851279044608889ce83ef07dc10386ae8ee31dcc3b882b88e3320ac03b87188bfb17c42fe874e93bf271c06889c493bb094c12441618bea1cba07dc16101f609ea4edc42b085e09ea4ecc20703ee1aa24ebc7290e59275602289ce83e708040f986b093a71fac3fb85e293a3081c0fb86b0939f00bc01549cd823604c422248f188d612fa224c449022e110a104c82f057223c42fb82090cb1248e2008922807b00b401e802a93970c9c1824399904e15d41cc49c9904e15d423a87a08f0318343ab43138f020c4a4e1c77f08ee1412189c313105d27060e689bf83ba07124dec07104720ad24ddc60704f526e61ab835488a3114c228883e936f20ac0cc8113099d26d608989b386220bea32ac4230caa0ae24d6c4fb08fe0e4a4d5c311105d26a621182b90bee19624d3c7e91209195e32b8658934b10342b849a386ea0d524d0c06700b90e3e27d8471071e2274263499d931a265c2a4499b860e20f24a4c82b035625224ccc26112b5265e0bb81a10889265627d82b882f31a9c4a286b102f20ae24c9c7eb13231034353498f985a30bc2f38c15183526360bd81730889261e1b38386930b2e845db4549904e1524456854a8ddb108c3d386ec8673267c19c4983877602721f3c477104d0a461f383bb0521260659f8b528a1f291c2878a4892ff30943b98c26804f0284013809c8293291c0a48a4892fb102413d4885906202ac44282d092f7302460d495785fe122c4ab497994de29da4bbc47f09ee07942b7497588fe15b40f284f692e7032c41249718366133a4b7c56b03a215924b6c14f02a209e24b5c1a7099d25a632f88cb0cc1259e1e0865e92cb20ac0cc8109099d258e45184a081bf209c2ba80de92c320c460b85e7112e3074616893692bf2bfc0eb8b0084bb2f4c12e8bd4837f101435681bf0ad524d616b893492bb1ac40bc86a692b706740cb883c88cf119c23249598fd610341be81d10ad5255e08d84f692a315cc4a84657913a195a482c57512091e7e0cf879f104d037e413819f08e21e8206cc9c7138a036406f82b492ab119413d495383c61e824a8c579107d253e5d28bba929b2eec5e5494b905606cc4a4c11d0971251e1928302919f011c46741df83be0712095c12b020e11124a2c5ff0d62081c3324943835a14f24a0c423057224fe2ff8664927b094c12046558bee1952096c4bf025a131249dc8ad098124e616682b4926f2294389858b109e0ebc30d83a68e331c64415493585aa20f2499c1f90bb91c660cc8718926317fc2e8492f82a619444538912925b15dc15c492b894e12ac13d492994ee2a32493c327122d24961e5869e8a4f209420686ad0936149c22449238aee15aa490c577080a15aa48fc8250df2209420683cb088524761dc865302961302328c47f0aea15b2097c651025e196248dc11312330c4417d4917823a0be248ac11d065e0be20d2c82b032e06940c7491388fe057a488c48b081a1fcc2b241ff857208240ff872c86d30da4416417d8a8e05f43d0490f905e2394478490d8b6a1b92485c07f010609e2484c5b511ee) (ReplayFast.packedGroup 6 0x20bc0ea80b88bf704542fd4b0d90721ee2585c81f14160bea584c1ad0226066403b8192960f147c4638860960b20c430188b504161b9a581c26700f2090a17bc989104a26c44ef82f691a71aac46986a885fb0c4c17e498b850623a2164c2c913132624043898a96030f2c37c866695ff16f45ab4afd86be0a0c30e887b0bc528de3458a3695af094c03c82448a471484291827a92370a0c48d495f8a3e0d321f3c62d07cd093612f824d0485244608a810f082922362eb89108bdb20bc15a81d300ad0f6641180cb15e50dee1d08aa315710a4607482a8809f08a4027823084db283c136837b12be0a442f68bc88743283c1d043ab941e0f621c0ca0f10b62a4c1c08aa710d22af443f83ab0c4616f44418b57153a2db444b8b8115ae22323dcca0f0f712bee50783aa90cf283c4334af9941e0e021e7ca0f079d0e76507839c87bb283c1ee4af7893e0fc42958826835720ac0d584b8811f023c021802a95eb02144114af3904600cc05240f7890a03da552c32f0d0528ce419880b0d1a1eea4bccaa70fda20544bc49ed899e193451947e5906614c440387e50b490bae17589ed056925261e18aa490c320ac4ff8861129125de4bb88a712e92bc62e4852d04f612142b74515948e145452445858796173c2c2467d96be19f45b04a4f93da293a545c12d1516131248fc91f0bae2092577c6310792196a46cc8310de223643a6490d8a2e20ac2e4879711562432576c01700221052575c5d7091615c2574c94710e21b4a44ec4c7113a131223cc479104d278e20989e308c92b9e1e184ff09e5285e4058525142d293e1758a4e95cb01dc4124ae38812110a431c3c510c5278e418848d13c511b606980d7094e11b42428ae2949b202c5264ac78a5214ac13d44a588e215d427d84a4958b12242324a5590661a5c3dd4045904a099c022802b01320e12507cac703fe2b1203dca0f00f621dc51e407b80f6295243bca47149221dc51a4ae391722552570c21112792b6639688d90e5d11562e485d715b220aa12bc45508b60ae20ecc0850c6901c6206844880d7092412b824d107901a6034806b045d01be038806f045d07160ec81c4892b20c41ba8494928f0a2c4a349d5822a2752039c07300f91cc6417873111921cd256fc429085a09ea56ec6d904812b6e37d86f9047e2b66048882495af2e446168ba5183a2eec55a87c495ab20ac04281990c9b20ac32684ce9287250c4154a9b8fd21474482892d0ad92a661e5886290fb06dc0d5856a8b231adc2c848638bae0bfa42dc86310b62a6454d8a9110fa2a0a555c73b0695295e41787cf0e5d23c641387cf02f9225604280870b4d223e4e782bb005609ec1dd88f084bb097444a43e587ca22521e8c3e5111d0e861d083d087370e6c52a4a0f80f6295a44aca0f11291bfe5078c0e87bf09b45d98bc887b30f7c4af829106f61bfa1ebc3d712be0f645a44a1187ae2d122dec3d7168509b61368a1087c32f341f041ff8b7a209a0a5c827105e11dc3c1817d098a1e840a581e503fd28660718aaa94032804417492f8a3e24ba4e0c20f1381279618c8a1887cf12ac4f2419f8332067c1f384c493ab01d44ea479b8f361e4c506830295a706640cf83e7097d2b4614089c094c72434415484b8d26212a1f7c83106ea0fba03ec00d00f9042e021810a842f0a4c10b4191876e298a088c19110550206040811087fb146c1f983fd07e11f5e42b87d69093212441140c3904a01940614acf836e06b44f845af8fce16ba566c6fb0df21bac412809104892b2e3f585a495930a341478278958714942254ac188d6151a55dc30f05f52ade14689be956b2f2c1f044ef879613ba555caab105d2ace023802a955b12145544aab91ca11d43984aa988de1192385c8310eba180c3854aa589fe13d227cc131022e13e21a9c7f306a620c2550c47b08cd2a7e0a989a28137028c430809a8a8b209c2a2854690ab209c2de84770a8a27821a9c7f70fd60d4c13f8832811b099c12440898112023413c4087810e208a062c825018621540624a9d84ba223a085c0750216273a54bc72710612a26544882c952b2edc547ca11178e09b24cac4ff132914be19388308a5b14bc296827a9517079c15c4a89975a08e45d7494d974a25341f0467196be19c45b0488796be221c5b04a87905612a42e485ac8e1318b43844a858de60f2c32f493f8dd624fa45fc56b116615a2428c8511045151645f854494ff2a0c40a83a9951a2a8a164c823133e0ea2036c2c900da0b4253ac8270aea152229ac44912de149a24cc40b0a6a1262539c68b0d1e09ea538c68f08160fc210bc217039226fa537c82f0f9e2802532c125001a00c43a342df819a033c16f83fe93370c344cd47ed95521fb45418a8c8323064443084b88bf317e4412474784f21d1c0154a6389560eca2a0c96f0ad615043554a2b884a28aa039c07300ea09e23e2ca0f18191dee2db877b0f891d86418832705a10bae17587611061298621a843304f5274641681d30455217e4e885d0817f02f442f80be94b710443534a598dd61a9a42cc5310fd61f1a115c82d0462216411545658b96159245ac8310e9622d4385449f893e208a527c77100060ad2526c5310fd21f1a525c6090e9d29163e787c694871bac34f4a4182fa1dc251fc3bb0a0928ee3c983968ecf1bac3b34161905e)))) (q (q (ReplayFast.packedGroup 6 0x143e2878515057113162da847709892e4e1648b92976313fc2614bab86260c0a2b2c52d0ac9111e22388a908892b2e419853115951d8641880f90ec12ea608e830496e704745b988ea973f10c45cf4ac18a422b025d1c31306052e7e28b85cb11d52e0608f8b8083c316d40f04b9d8b7e16b25cdcc350e251dae1b8836b0ed52e5e09589cd09852e5620486a6875329dc1d483a097271f5c4148a509723172c19a4b8b884a292a5c4c60f0d4d1e0e3c1830288cf11f42334b87895a0be25c1c32f140e2e0417c408b84ce022a5c0c11904f12dfe12f876a96fb14942da8b7c91bb169446e844a8187209406480c296fb169c45485ac95472a8c53340d98fe603625a7c5bd169d2dee206856a96cb189c28b8b6496f3208c4cf82f6844f089c4a84b6d96da1d2a5bbcb0d102a209a3fcc8270ff220545864b758dae1b541c54a0185062aea33acb4b0fc22802339c6730ce92dce45585ac96e3095458e4a7f94ee29fa356c40d0d59093e1f5824e96d70a243df46ab8d5a232c3554109866e0422380c80b0e012d862118b6096d3172428b89c68f3b20941e586f916ce247c3ce8ade880f101c22149258df2249257cca1d15f120de41b881496cf173c25988fb15be2b8a5b2c6f30b9622dc5b2470188621c025b2c4230c020f042264b63976e0f82084c0770211023603c808c95ab20ac0898ad48ffb28445ab415982b21ff25b0c3c30cc1271e23f8575138d2d7e2118941078625a25aec1e50571255647d8954914f229c2b74b5b8c0a2bc21ccc9c9073207fc24f85d285ff23ec13d83c90b920bfa2bfc517125a15421d7c8310fce15fa1d3c3af074d2996418848b14c9146628c851b161d0eb641585170b920eb25aac60311b1045e08b82b8938f15bc4538650938b271c12b89c49653224c1a64109833204245944b5186721f225a7cb57169b2db45344b499732210a127c24f16392ce620a839e95f7276c48f4af9814a20b2532c8310fe6183446c4a4f984a293c6134131948e04c452449bf843626fa022c083008901ce009801500e511b606e853308d9219e008800f14c90f5e43383d691032be41eb486990ce21a22c5caf910d10ebe2c583ae8e971d2c4404abf8e962e4a534c74b17210e6e1cd8a6880f701ec5344a67957e2bea529ca5314cd2c2659c883295572aac4194afd82a62c22550cafd1065285e2188a16943303bc50c496181b603744b0467d8e2219f24e0c4a715412436486882a85030a044e04a138c52284a5a3c21115ad28264128a1d141103662448564800b271c4e2800501b12d16108825304811596206856495b72b6c6124b2d8fe617245964b438b9216c628b85b0967b2a8c41b4b3b97322e8259cc35f07d221ea59ac4890a3215a2080c10104f52cce12983eb04811d360f3874c8e071c0c3ee4b318dd62bba597c7f3081a175c596c48b13e126164c283e0963f2dac58f47d18f8a1f42595c81515452c864e389c516420362435c82f101a21ac1554b298366064a593c5390cbd20e645b890505711ee641c87b8800b001412b48418dfe307241cc81b107119f628c88408cef2d7c5b0867d0ced289e5138b1e867b20ac042833c964b2d4c5914abd957a2bea175cc2505d6309a528ca5114cd2c8e5b48b1e96430b1412b4adb85e2309a55cc70314f113be2e784ee90371c0c3fa461b9036186a543cb4116a52a065d08a6b96d22c7c5c643a195720e82179c70314f22a32178c2f105e60ad252ec5c9135922f66128503184d21062448aa88b03010c03a88bc88bb160422e439d8b6a209a102c39d079e21041028b36941f255c4724a01907621024ffc5190a3609ea05fc0bf104926e6419821115f9262628f84b892d720ac2988a8692a706b404884b887bb121423242ad901a0ab41b483dc8a1328d428447c1866e0d2a284c7d30a111bf60ff89fe8a1320a438145078dfa1f0223ac82f01c603bc23a8a008263141c28482b8822f045c09884f280770db44dc402d805a00ea450c39d1081221633088a10cc9213e3758ada8cef19dc15c4195905606544b546758aee15d44a8867505711d56427861a86af20cc1ab836d0ea909b64428a5d131209b21d5c885131229741d54381910a254c1c049f994ba26244fc47d192a61f42420c8851081220644288808c4722143114035931200d221cc885131229745078438873b262452e839c8ff3262452e87f887ab262452e83d48bcb221452e8989141e17923e9c9890fa50cee4c48a5d06750ce64c483388e07297438143b194ba26241d843db94ba0f6a005ca5d001629ac540458b92a6162a30dc9530c352c7e4428b7e94d329745344a6794ba299a3a5c885170115fe306874a88bb15fc22e8538807700ec015487b9066178c43d834c963b090443282469637099c048823e925b15d4496481981d220621eec4790a8d022e045823e879f29744428989079e210444383dc8a070bac16187708383140c0e04ac388de295a41bc8370741297e41987cf15850a961dc82b885470a8c1528228910f221c5a5495398e61fdc63a488596ea20b410a8b768fdb2a4c3f64749891a1fdc3a4888491c30d7c419836911c223742d241e983d2254a52eca5d0a3e297a58cc83306be08441a64b17810a09541204b159066084430e4b138b9e2092588c7c518392c3e317863104f5117e068845e8173) (ReplayFast.packedGroup 6 0xaa44358479068a013401783e9053d01364178283010e027402682a105e22b8445a860914c102060198823010e2b842cd85a3145a209a019c59b0b4600cc3f380291046166c04385a31466295449e4033905e1c3442c844a80530c4408983f6804f121c24b4025810e208c019819915e625cc1298827004e127c014802507b220942cd858f0b46044c3b98ae1010208541f58833057e03ac56f813d0f7a26aa5ddc8330422187641983370c3925d645c87cf089515664ba8921128104260898109106215641888ac49723094c1fd4b498bbe2e42554c36906be2b2a2acc82d0ab21b5c10a8773104522ae4198337165121663e788268b331dfc2cc45598ab220cc084883102261a622acc82f169215641088773104515662cd858f0b3e168c219843510b222e441387cf179e2aa4237855890b310d425b843311722fa445588588ab315643d04b49905e168c5024a8f86222b1252bc321065a20f24b3c28911da26d441741098212021c4b3843110462b84416410994ae208c2cf808712ce2094413882f0cfa042c084800114c22b844164a5792ce0a0c188811305f527d64e883fe92cf044c41989f5105e0c441fb89671066166c2d187e714aa20b43b9882293eb20cc386859b0b4620cc41387cf0895259e2cd8433106610d42128a32918719bc4b343bd84222fb21dac8230142028c1dd8ad281530ed41de80a88b33295c417443b8fce166446187ba8083017c020825908751b7e5478b491771190628f811081eb03d436e81908c632fcc41740f581ea1a3437589f50c62035406986df13b603fc08188250f261bac34686df010e20ac30686670cb619bc33486410512245420b87b70571190641587e70d1a2eec4a58915109a19025ddc4170f6e0ae24fac6cd032119061a387ba87670f2434f40f5886a2eec1d9880b0d1a10d44fa86310c1a1bac32080f50f26199a5ddc0d5016223ea479c4b111e52ca64198b29069d2e4641782b50ea230325c5c8f7097d2df614782f896cf0844046449387961e4c2494b61905e0c442ef43fb90460ffc5e882b487e30fcc1fd83f094930c8c49a4a47884611320fcc6fb03f2134a43ac41117b90e6e1cd8a4700f60d2451188751491117e412845f104520de41b88268cff034c33f4b2b84ce1bec30684d292db25b4415433b86762caa40ec0d31039292e5c08bba93d30cec5f049bf81c62d824cbc0db1715257e5b38824927320cc108834a8ea71bac3a9455f93d2157a30bc617106123563878a4a914f14744af47c396fa20aa31bcb911049187e419861f0695112e41987c311aa112a209c6371065056610c8158868b12cc20941a383460d122b6c8a70ad902f60db80bc888f111c4124293852626fa2d7c939175916662d788328a9705d44cb858d0b32152a163c6e1058d1f464178c050fa128be1dd809c8b5706e451785aa90271e4c409883090e30be44388302921f20bc38687cf121d0d863fb836087c30f845dc8b85108523761878b0a8d8f20cc46e844b10620a24363468990662374225883105121a223d8c51f0fee1ec41a544f989f20ae24c8c7f313212556162883490df26541c9447b94160be2234c7e70d610b4e23d846912a9070e41882d310de0b3a080c1c302011d4e37d86f90ea60912606c1d310d5286e0eb822892732ebc5448938855b14943e787c2854320bc24f80610ea20ab214fc2a101da0a7c115804f1435301e0a28a0a9803207c0a24bff81922122340c27d0d01071e416825300be08a20e2c1c703892ff620286a892db06b44b684b8845f075c1174a05940a20ca221c44301a2113a5fdc82f08ee1f3c4774bf99066202c3468a059596236c5024bf7917220ca5fac52517e71f3c3df4bf1861e0a0c43948c5904e149441384770b6a23c20acc05f02b11ede37587e70c1a1a344ae455f893e1eda103c8c50abe1e820fdc1fb040e19725f7c31305f52fb61b487cf10f52fae18e832314392fa63e7882697cf1ae4360883e949717d45254be587ce186413d4b018f262c025f1c8330a3a1fa421b44138a6e104a5f0cb2b07412f7e375868697bb1bac2d44a5b94b6190a273c6eb09cd2f6e5dc8a8e8a8f127c4f48546948b14945224bd980e6208a5ebc6ef09211cbe0eb81cd0e5e1dfc4174bd5879a196a5e9c435086617ba52bc47714ad17be212827b096e17ba5e8c06110a128e63468a3885230a444174bcf8f9e22e43e34bcd80be2142516c7cf14592f2e292827b117211bc4aa4a2d8d1a28b2549c5cb13e119fe243895483d305f40f482b8868b096c18d405580aa19fc1a2497994ee2a4c4bc4a6590621e4c5324bc99046256c0524bc78df61bbc1224b2b8592215c51e8a5114f20ec45958826978b0a3c146890a978312a41c7408d84a602324acc5cb12b12efe47f8830906f0f5441b4bbb811e09e23e9c8251362277c3e94ac584fa0c9c18046ad966e19d2220c6ef0d5902f62088441017928ce41987e71465261e30686f90cb50c6e18d898688031fa4200857093cf18bc53046818622279a2d8c087010a15f202ac9510d020d12029c4310b61014602982ab00aa01440a040598c1e1252029c05900a6050240ec42515890dce132837310392ed624d892c80eb01d4015408b882a022a2d8c5cb0b612ece3118882889311242934143821a050c0a049d593aa09e228ac90b0481)) (q (ReplayFast.packedGroup 6 0x1a172c37905c9265e08e812714bd17b606e853b132d12762f680870af90aa64ca84a90b6a0e3c15c83b9093a130423c8313055100de1dd8037097d286620686ef0d4d1f06188810d06011966189830f0cb107c63e0883282db05b40f848c9905e1f3c386890f0572232450c4b499046242c5e641298252196a59cc62716bd22de28b85cb116d1bd637d86450c1a14ec37a4b2d8d2e20ca592c013001a0fac1ca43dd84f611ac1ee4b1f85160d5241dcb23163e221c41d4b1b824a1b4a580c5d7090a0df2579cb6710592bc6419869514092ba63f38bf4937b1dfc32a44c78e0e000c4de439d88f20e74263456f8ade130a56cc7cf16512b0e211844d0f260f0c300494980f60b2442b48b395ce22cc4a44ac181aa02c43bf83b717151fbe0ff85b5031d1e46133809104220922103c833104e147410387be8a0f173c40487ef0f22141a227c3cb0bae113a556c7eb16f50fde086828907ee0c44417870d177d2a9e089864c953328d44148a0e88a725e455e442788a6109a519ca6d12f107f61e681fd09a502fe4128a3317aa02fa1cfc157073d1a6e18e832310790fc634d83f08a1314243fa4a91958620ba4aac9550b5d29fe306879315dd1c8e3918bac94b3183452c487984a61452436c86d10f2221c5ab43a387462092533c8310fe62d544464a5f8f262a6251bc32f05f11f2616487c8889f103437c844e9467012413380be874320bc2fb875d0e65064e4158ab103260e82507ca3d14a1101e4128adf080e09ea4d5cabd14ce064c55747338e6620ba169c0d301ae037429b82d281172c6c10d808a92030ca42cd48118b9224020d0c05f102105de0bb81a10bf11a160e781e70d09269613f8a9e92ef2b6441747018c4e1c02372c82b0b9e1b924bac6eb0c0a1a9a207c5d7081a103a4b9c5d7081a27c24b7ca91154d129623f84a492cf2d2c3f08b248f3b20cc0a9879c866b20942eb833492c32bd441548e58e76245245dc8e50ead10ee21d8832825304a433248b5864a0be2458c40d0dde126a446c2b9125a10142b848598b9610344b748198d1e2e523dec5cb13491e7641983750c3d1e1e41385250f411c2659c8832806709ec38480328e732eb41198bae8e6f17dc15c47338e6e22c4399472d88ee13222c1c289106628cc405868d0b051c8e5f38bae8d671c6c30389608d030ca4180462f8b6a209a2f6c0851045177e212843a8b3f2b0441345858c1e070a173c77f0e590b862da89c285bf0b7c17082e71439045e2c2811683a32c3c375865a8397072c0e8459b895a0be20e8c1d10f410f7649583dc8b2b11dc5c5458f946620c22c1c8e3106115be45d84bc8acf1bec37982448ab318bc27344f3904a1be431b44458226204a207c56f0f62159a1fdc11d15490e1e108878686e702c438488f2868b0efc27f840e865706bc195837285e3289441642b78df218344ae86a7084610244f78b008543147c0a9888c853f10343f98bd684f320941e586f90bae103422241fb866e0d520e9c68d0875068e1358a1c8327054c4138a6d14fd05c60ce8386821312142e4892d0ad9041641a80030b5d00a60db85c9099d009e189832906010096084859b010e16542cf8113004e20c40148833004a0aec2168435020a03fc41288230332059c3f581710052021c01284351046168c5128a0482e320bc340881312ee25a4075882682cf1c8c50a40258052166c2d18025140a05c40748826804b044c084882f004e20c43408813005220cc0b380250b36163c04385950b3e208c0d181931046094c417827d0622177c1fd802103a617b4150836510a22fac18041938fd620943ce83cb0df21034302869309e61acc2b58827139a07ec49641678052009c012859b0b1e021c2d18167086210cc412882304a6064c07488268327208c4188113105e0c4413e85df07f600840e98b4905420d9c1b2885117d60c020b3c029004e20c42cd85a3104e059c4118199010e044c21488250e46076409e8a1482cf03a4417831104fa044c17d413d805e273c05780a481d325d4419404d9172297a014c0870052021c21a8ae1104500a6014843315c2208a014c04d0052166c043859f104603a413d86050bea28dc57040eb9242108a074caad104d02063fb87eb0c3d01360138831051620bc188811305f500a6411802710620a2c0148afd02a60dd4412861f085a10a445c882f04221ce2014c0870102009c4188ae90212166c04385950b3e044c026802710620a2c08985e100510136417881312ee01345704081904a10c4570404d804e20c4145882f06be00941888b490586044c40986eb0c4e2d7a014c02710620a2c084859b010e16542cf811312ee2b841e98433086a189c45c8b5f005210140178075079a209c269857716b500a64bb8b5f080a00a419b8827000215dc578402992ee2d7c070861f0fee15644134027810e208c013883315c2009c41988230212166c2ca859f086210cc21a882515fa160c20289670052009c48d8832805300a4417403394e62352014c7f309161e4c5078780804f208c1298081105e00a401982830622044c013815b103203a424682af056e28ea013c087104606640198081105e00a4012859b0b1e167c089804d03ae073441380eb05762b840138433147103ae1f48279066e01f40c987390822059c596404d905e0a0c1af83110fce) (q (ReplayFast.packedGroup 6 0x1622045c0fd0816022c3a1873f051223b409383251661049e43888ed024e2094386808b0e861cfc598882d10662d9c411412791da022c3a1873f029623b4144859b024e20ac413847711da16d4560414b864a1bcc57741278e7e0a244938862811703f40a5808b10561c4438780b1024e0bfa0a5c40b11d9049e045882b051223fc41384770b6a2b02045c70d106603f439f8289124e102c4768127064a22d42cd808b10c62092093c70d01fa102c47682bb10660a24493873f0792052c0938997024623f4412841508aa2cac11f414b85121c3441982f90582249c07e814b02b61054205884f076623b20a5c70d106603f43a287110e7e1c3c144834b06a2102c57a88ed05fe144c1e481b709e1022e58d81230115040e17786bf0d760ae207ec103104a087c144814b01fa20b20a5c82b132e0be207ec2890e1a1d043a28103104a209c28b883304222a4c43d85b508ee0d8c5508bed043e1d0c388873f10e2166c18182f90f0613bc08f839f12ee075c14986f9097e052c44286a701fa05b2081c70d1066040c4168211163a094c41141038e1a187c41587430e8a1d04388873f051229641a08a73161e209c416879d0206147c04b85690aee0f2437584230ccd040e30f882b0e1a0a243a08a590e8a209c567871106822c3c53986910dd61d0c469873f069a0da41e481910cce040c04389d9031e252c41184f510aa05fc4ca4589876e1622339c6731259187e3a0870f0e22298452c868f14e62c3c1e488f286831a3c52c421f8e1a087c14482c10c3e20b210fc32505821d0c3a08711043e1bac53f8a730d4d087e3868833124a20941a086fb10ca1a9c10f882d127a208a1a0c70d10660a2446a83410bba208a46ac5e3042220b2444c6eb16712206193814290db2a3455148578fee0dd4368433986722944529887716a1114e2658a9887b70f6c2294035899600d241bcb6f14d120765b78abe8e972dbc3a54819942221b23faca1116b116f62de886c87370e6c53d47dd873629f2005c39b001501ee03d8a7a8faf01ec53e47d580f6002a3e8c9f90fb9177e4fc87f48a9727e453c42c985921f5a290c2c910ad0ce619c87d689930c4c194830282cf01dc0b3427781de1322139c98d0a9504860908b7284e309cc13882770a72189c32b429185120a4200ac01516910e7e1cf883287bb177c419439d93fe0f72084c52102110cee19d883683c71c740f140ed81da0e723c4c68b12e90fc621583f0855b0ab4419477b97fe208a395c7d50ef50bc634682f08b33166441746f1947620c21b9c0d306e5074e0e988328da32fd4419468181c226fa04dc09b104517b606a85ec83fb0ca40fe42d38e2e0b4a33fc6ef103107e619481f882eb05d408b46598a2e1e5a1d8c8251362277c1d8465389522654396462b8c561a2c46a45ad85122c2441744c9932a11c42644595823a0a244668927106116262da85948a7f1c345f1445390b6114a29bc199154d0f564a48ab107aa29f44408abd14da25e2229c4531101132e19c885689272a0c40a896e890f10343f98aea887f145c06b84af08d6207221ec80b0b6a145c40886191452202c29887e914c201cc38d87ba87ab002c53e885a872f0f545bb4379980a222454e894d0fa102fe41281b9017d0a96194832709950a4613e8291094501ce03988228523076c1d741e3890e28ea07fc539107e1e2433240738f26078c1bc82830c1a01cc3f38087054a0e5c21e882501fe2e045528291087e1bec3688b47105910fe353843f02f111f63068625105a0f4c0bc443f82de27ba07fc7e700e618341bc828303c6021c1528397087a20940008aed14c2177437d80ff165510f621486f915be27bc3538001170610f2148c291087e16d4413443f9782209a1cbc29109520e5c1c885891782209a1cbc0870c1a078c15287e7056e20941cb86fb0da22d1c41643978d4e25740b7842313de2bcc33242a58d1a0bc207fc6a701fe05bc13d429186f20a0c188843f05220a9437d839705f50a9630687e7087e1a9c0b7829103c60de403989ef0549119e12a8242887f078c34b868d0d2614ec56f882d01fe1e4c4128b2b15ad0a9614182a50506246421f8870854b1834353816f0f260c4432d80ff054a09ea1cbc9110bb90a9600085fb05f50a461bc81e3050601cc3f3880b086210cc21a86eb14c2279c5e98825084a00041488525104d0a4651583110bf61a040eb860d06d21cac14881bd13aa0806240817883c7021c0f18ae11059078e0f1837905061f9c34687b70ece1b6c36682a517e208020bcc12902f10a9638e8537050611f4152812112021a641cb42a58e3a119a100c42310e60c4c32c865304020a920f1c7e70e3a14dc06e80d7010e124c3c9867f090e20943c081e3105a2b845b383d30f6e2ce21bcc3791016021c570882c887f244449943858f262b9c1c882b886f320bc04383790d1a0bc21bcc70d0fce29144134159870a1bec52d4073905a10fc375860d087e0af421a84250d1a10c44128159149a0da4298880b001a004c1f480150fce1a9c2088073066e209c1bc82bd1472075c0e34379891217241bc87b2887f021c0068013142910f621f843d0cb5124e454842915be23ec24941bd905e1a040de446593360c020dec7570de20b7440641a9835206f44cd43798966119429f85ac85ff1e4c17f40078b72) (ReplayFast.packedGroup 6 0x138a036c06d0b6a11dc099c4a909aa2272036c3cb0c4a1aec411882500f20f3424c81b900ca1894419883101f20c9c4408667028e01b414486d10fd501b64118831037601e4036830106de0c5c09a813315f11aee419870d15d1030641280c103760b7a117c55f045e166235ac7e11699138e27183c9179512663128499106517ce419852515e203a224cc7eb0a4a13a427183c90786271c17f8499111a14ec4f788b90be62f2a359c32704fa1f02156c8330fd20ab231cc8eb0c7220b21d0c2f905fa1a0c14483a08d2305744724687823a1a6205ec61b017a025a342c6e30e551a0640587c28ccf0c9c08681408cc31bec12343418fe6102c1a046258c4a299231dc60f09c1189631285b508ee1dfc2e24639810e2d12312c327051621c20f4c73111de07a2182c327061e0c12127c27f049d1886419870d0a762ba230fc83b1719064651e81908c371fcc48246078a3e149458c45fd92a215b22f8c7790981073e0e7874c8bdf0ca419786648bdb149441941cb839605f415c45db8a4a202c51645c589aa28c2137c83305161c220b6c833084a10fc0b6424f84220d7c54f4017802e093a081cb23103903fe30680ff0f9615e4081870504de2ff415c459f8e660da450d458f92162d1227bc3651019046e08d883484b320b412c805f09ed12063fe84808b132eb411b8bae86a32cfc1a8456f95721c0a286c6b511a5046e2868722820f046c08384bc86a31fd41a842878a2a0a1c439456988e22272298c28313650ab6419870d055914be30d8c350c4113de41681d506be08a226fc0e301de03cc4644065904a01940648642898f18941d144b789fe1fea240cb4d13e620da23ec37106d620f223cc125105611e4419880b12d511e6092882b0b6a209a1c5c28904fa163a026c04d10650e1e197887086870d7c43d42ef932a0ae41dc856e85cf0b9c41742ab8b6a284c2cf827a83cf189404488310746079c41582ab05de0d0c0eb85f1070e20b41af882705160e2c5b0886b098e08ac411438b85521b0c1158822870f20b4302869303f62f7c34388250df62d1c4114343905a0d0c37d86eb0df220945a3882286871a4c31286050e9e1ebc155895d08461742177c21110590aae0f3882b011220c4145800105de20ac41888270556080a177c82716d2080c18882ef06be20b2177c9a302ae045444842ab8622244444841eb895229720f3c1e706be20b20f3c82d0d261fac302882304a608443a9808910620a2c54f81fb104a02443128ae103d6209c28e81e70ba2271c336866b0bb2170c01483f501bd079e349860504a618940f383290d05080e2da8bc083f71be44c941ef86262b120f5c35f05160004505812502e607ec03e87f708221e220dec087048105ce0ae8a0a81cf04744e54089837a181c31280890f26221206dc00f02ae039a044c1eb105a08440de8173105e0a0c04480010cde19a441381ef0cd219bc416835f0422189438d860701b626940a986930fce1be42f6895d0c7618f415c84710d0a15bc37e84bc81b719b433586690cde20b41af821101aa036c06e87e90a3a1e9c41c85db0b8a0fd42a4849f1046094c042822903ae17bc57041ef9056080c0f7800f0556035406d80dd096e17bc31c8700855721e441142038a4a19a4337882d06be0d543fb8203105a0d7c1aa87f70cd219bc312871b0c0e268c34986f90bda257431d863d057211c4342856e8407172c41c42018df226420f5c17303d602220f7c33702ae209c41588b70572147c19b81571056172c4d341eb905e0a0c1888872837b02240b981eb0d6620bc416835f042200040de8b81038e208a0dec0890d3206f40f586070e361fa43c9861708f907ae06a80dd0a75079e11f82ef02f106f64128079104505ce06d80dd13de0e8a088cb410fb102263c986250c0e1a044928825011220ac25487e90e361e4c303848b0eae20ac2e485310c4a01cc06a80dd09ee0e2c0f387b5101617f415c86f509be208a044c089104a1be41e587930c0e134a044c0890402122c38d87930c0e1fa43ab820303d607bc00086810bea20b4417882709161fa4145851d125a04441ba838682232a6c3d98569036e10440888bd91415056e0db818e8223044441140898402122c38d87930c0e1fa43ab820303d6075c0f7828b0002147c0ad815d02a60d0c0448a0b104e1a042fa8a9b125a20bc0de80290ad20b74189831103fe0aac23c85050a9e18f40b9866109b22a2a100c6250bd907be06a80dd0b1214bc41181ef03d6181c38d87930d02080424086fb09bd162629d86070e3618943a742018f261f9c37886eb0401161e3f4858689bf2d1c41644818f2611a42d486f1075e120426f452f904a1be43c988250796181c26945139056149453142cf90620b2c44982ce89df0a24386852f05f112ce415807712e111561b48ad88877208c50e807717910e8e2fa884a82eb20941e5817507450e7e419853b14090d8e03f8a1486a32d3441b888716a50d3650b8824869707fc2da818a817311e423b882f06be02e217fc4b301ed0b261648a5114a621dc3e442ef8df6090a160c82b012206cc25c406f80de209a139c8250b9e0f2c139406f86f62052034c06f00d20b2a149c5170f2d08fe3758178843f2c34414881a832329440a4833882db14ec21d414b903605242ef412790620c940e140fd8efe))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc35d87e70bb61a5c23787730a4a16d4372413988a2111a04ec03d105a094c06d80d905060a6414289b90d76176c34b828680db016401e8925104900f6416825301b60a2402c882510620c9c145828f04fa2f1428b88330b061f3c225803d142a090c08f88cf0df62acc17e83bb0b6a11dc2cc84bf00da17d40de88f6807b036c418828b106620b428b8583178a0a3c01e810d142a2244017882d04a6157c09c809c807b016441286f901b620c41458833051220b428b87cf089620044038583178a09f4147828d01b203e419385b508ee16643bf87310bea21e450a8215023e00f442b84130fb601b40a18633097e06f45c54143828617d43bf84770b6a19bc31f845d0c7a15445c5861107e619520dec59d0b262b8a0a1c8250df2029c4b4860f0d4a08ec1658447071a140a06dc059104a036c0de8387028506f606d88ff1061050e306879300da04ca09ac431037904ce37c84d281b703644168253026604d41a1855f028620b406c81350686157c09985db0e1a1f3c129847704220d7c114872f054e036c28a41438d761a5c1518872826b04cc41682530b6a11dc560877f00b2209409a8133105a16d423b8ac10efe016441280d9077a18944bb85f50bee148c3d0817d026e24042cd832f028504d641986210d761f3c38685db08ea12bc24b8697026a1cc409683210e7a1c1c201866109c1050e4c386f90c1a234432e4137913a04b45ae4133905a094c06c8831064e04cc1a1855f10e60be4151811f02320faa099c82d1062145c19385b500b2209406c813310662e1c49382f90d02047c08c8a15010e1b92099c8310a2e0c9c3bf84770b6a0ef43d0817d170e227409681e50e6e20c41938477077a0fbc52082e6814f1be433140698fee2e240e140679306270a02cca65026620b402c832702160434419825300ce084c56485d30601019e06c80f9064e04cc085882d00b22fe42c68253037201e43a98ad7014e0a3c564806700be06840b2806d0032005405781430d3e01a2053c82d00b22fe456b813310660c9c08687cf0a2e0c0406c80f904a606e403c84770a8e04ec09b8139014e02bc3334133905a016441985b508ee2b04134882d00b220cc3f5807908ee16d456085f30f9e094c193871b1002201c28b858d02660ab410a86d11172102c35582ef041a0e8c2da8bc087471c3c23b842312d21e843c6895085df102c3bf84770b6a126c17785b517810bbe17780e10e110ab641987eb00f211dc2da8ac10be61f3c4168253064e1c6c3804269906210fc310405994ca16341298211080e1d4c06c832705160ef428b85b508ee1e8403687a7089a016433140d981b220b41d1858d104a172c134882d07461634412856b17f22e7c3694269906201b4156855504d116361298b0316ce2fe21d1c3a301b20ab4312882d0422094c3a9869e880f189c58e43a381b20e8c412858d074620c4203882c8b1b17cc1e3842d09e5101e1458825064e03642da8517170e014c44a8ae087470364416825300f20e8c58e8ae1042a28121d1c83117f2145c2da85c902421a6206cc82d0746145c203882501b218dc03684f3085a1c8c310426984a608445708247010e09a2075c7f30c3603aa203c637105a01e41d1840710661aec34b893c880f18dc416807915c10e8e31b88310746101c412882d0ad7172c19385170ad6172c28b828b0c7222d22b5c8330fd61f3c23788eb05f22f141448a250f7d11be4198087085210b45128704880f01e4133863510590e8e41686cf104a18dc1d18629080e094c043842915c21c8456e440780da13ca1d1c8310d9e20942e5840d0df2145c03684f3088e1674214858d085a1cac3f587cf100e20044ac83a31172248c376856b080e12844b4857908de27341c6889d0eea08ec35987348e571b3c03684f3010e18dc57088328e4713cc0438ae08e43085441987eb0e0b22e436846cf8d9e20cc416825310620c9c03c87eb0f9e1c6c382810d02161c841098ac90602174e2af813b0272174a390c82d04a61d4c41883270d9e20cc03c87eb0f9e1c6c3bf806d0f9e145c2da88c51392128407283b90ca51c6e4198add0d2e084c107841317020a2417c470f81c203c4384c3f30afd1c1603685b508ee2b043bf882d0d9e20cc40088070f9e1fac28b8787118a27243d389690e021a5c20988b908160bbc374878d12a10bbe24d82ee8e031f3c2da8517139223143bf847704a61d4c25080e505dd1b3e31b807915c220b231bc6cf17f21c0431287050c6e2d9c416470597f21894521470388222822380c831121a1a1c5fc40758dd6189c52340498092047c03a46fd9066149407441078cde041c33145558dde18da2a9c5530aaa1a9a37ac40b0d4d167e2cf87348c6f2094218863686cf2a0c40a886c868720cc1088342864304b4537425b860e0c841804171861a0d9c12d81708de72a8c40a46e3861e2ea235fcc2713fa1c8420d4401925a100235acb3716961f845a746858846208212cc259170100166128c2712fe0bb4002402190061a1200fc99f0ff10066010801f0032208c03c8b908b8b2d2c3fe86b48b672a344148ab889c72d045a98a2689ab1f8445044998b662e7218bc1b703662dd2117c0e101c619da0a3c0f101e619da09ac82d04a6157c501822e80db01b408685b508ee1dfc2e2406d8c4a20cc03686930d2a) (ReplayFast.packedGroup 6 0x8dc116822b093e075c407812e803b078436b801d0d0607f4345868f0d8a09ac1898311061a0c1c31385e3062e169c48e888f1776073411581cf015a28720f0c82500f220b41298249011a189c3b381a9046e08b424f880f0f2608fa0d4c82504c20c341838079105a094c0d181a900c901fe4198831007a1a1c4864065905a1ac44ae8159013a01fc03241cf845608a424f880f0e0e234c20884050c860f3425041b984fe20b41088259060904d660482ae80ff20b40308239045901961e6866308460b1415a823513a100f6010882f007a20b4032820f04262e045524065807a20b4010882f04a62a941208247023e046403f890b03ea300201ec03d124a0192085c6f912fa1912032c065104a099c41680790c6903fe44d836280cb20b44128021105e0194188810b01fe084c40f887281ff209403c893d10590196412882d04a601e412181e1166e1f844d884cb14460ce43eb829b104a20b45cc8b85007a073c41987e70c1a2d2c07f81b913be01e461a8bc3004220bc37d8275042a083c109809d17021a0c19381f903fa3054032899f00b21fb4434887f0c4629b42658a2306721f5c02c87ed105e2b6c60281350de61ad41558a9d112e0a5c1d3828f0e2630b45888ab5129e0f0c4aa4275904a20b403c893c83c320942c08021105e20b45b88213103e23a20e7c82500f22b84416416d906610fc0b640ff807a2cbc0e7882500f200f43f98517105a094c58183730c1a2b8449e83d30426083c20f8a551702102c144871d07ee10944f78bef0f2a0edc25881e10c1a145c33281290cd603ac21185bf0b9a09d42db80fe82db05b4205864484eb18343f9851701c2101449086a90b7e173435b817f01fe1f3440b41cf807a00844178275154a18344128079105a0dcc341893d07a6085420f840b064e0ca430687f30a2e16d421f89ef0bde05e407584710c2e073c2c983f711390dce412882d00f22b8441942e3851e0e9a157cc05105e0abc4c7871304ee0e9c171889b0596179c60a42758232047c4128079142a20b2118cc09055d00f601e882c82af2d2c3f0887e807b20c401e8021105e09f41408a0700262e0a064c49b0571013e3028992807b0084417883104fa00f428b89270f2d00f65368021105e09d4418803d009e03243598c0504062e645c28003106209f447486b31446179c60b8c35178620d41b9825310620c9c13e835f15c2125410887ad0f6a268c041860f0dce055c38381cd04610dce493834900f60a6c3f08b3716962abc5c9858b12f221fc55e86230d6a220c4a78a9d156a225c5888363852e30b41d38713051d09d601e804f0006008441780c90a2e25642e587eb12460ae420687eb04a617fc37c86a909361af434a82150d261e94116849f04e900f65c2804f00060084417883104fa23a43f08b37019220044038b4b0d66288c1a485b50bce305c61a8bc3180a20944d8807906722e643eb829b15c212a4536897910d221fc311803d11062a7444b8297074e0a3c3898c2d16222ad44a786b5157a249c557403d906a00f42b4426d8bca2ee41364321976e0f7a177c84718550b4637f8898859f1bfc60f42cb8f8a2262157c7c5183d0ab65d38bbc85572e9444542a7974a2ef2005c00b10b90a6e3ea885a8533002c42d429798be2292149cc5f10a50a3e62f8754850f3184452428598c2214a13bcc610ea903fe3f480fe84eb0aac41342718b6a194a009c01306c509a607982768477145c24c410d821a2a3a07ec283071502c605880fc841b254c41541e58b0e20c20f1c659105506f613a8270802b004c00a4143841e237a09cc293105504d602c87d08237078c41840d98a560fc2036c4810b890166164854a809f0084417883104fa249c06c8801100e008441788310d6616d4193806d004220bc5cc8aaf01b201640278c5f170a1f845a5882f106209f44748b370d66288c1a487d50bce305c61a8bc3180a0b243eb8815070229b453b406d905e09f42cd8134809f20c413e8a1304a60c9c0f387ad0f6a08441af806d07de1d44181829b009d01b64188565081a1234036875103f6183c1674059804220bc418805902362aba02cc021105e20c435989b1104a01e45cc89df01b22004403827d11d216d461a8bc315c2317c4cf8b8516961f8451183490faa0ce43eb885b166e162c43f86231062152c3f68abd0d6a0de44aa83b90952016209ac9550772016208dc27d124d0166417827d175a2ebc54489550b5e1ae43a880e300b2130407680db86260aba06cc82d019320cc41882530422145c064811d0d31032606485cb026a298a064cb1d104901a603482d0818b084c4d040bd84fa0c9c371409d904a032c01f815880fb1fcc05e404b904a01e441680c900c203140258a0280db20b403086ab0472280a02ccbad175e20d43608510806b00d4528404787760e6201ec8350a16046a015c8c31281008602c8825105a00f40a1806d105a094c06d8059104a03643128295052e08442c7890b178e0084467873b02ae01f4208878e80430164412882d04a602740368211026a036c14a829712162f1c2c7803d0c4a0a2406c85b508ee0084315877f06e60e242918139023e011c01583bb138504e6412873b02720af42ea8809121104e623b85b5052a20b414488250e76055c15e805f00fa23dc2cf841115161d643ad81388287)) (q (ReplayFast.packedGroup 6 0xa6e34b868d072903ae2e180ea852b20cc3e788b9086d0a463f5860d0f261c342458121117509fe242861484b720cc12d87ba84eb06c424284f884db0c9413e88708123024431a426187f2188212dc8db0b4909661078ab6837b10940de425190661f3c29f4201970a0802119c0f10a3a08ca125c5170aea120c3de424794e6149a0cdc25103360c6a117c22f106908f60ff838e847710142bb88be84730d641b58b1e846b1fcc24585c9111908ce24585d7080108b6393882e8457052c55a4229863e0c1c181421f86b20db41a741418282300a100c8450dbd052e59d82ac809f1be4349804e81931fac29d814b019107f6141887a838f09840e341f58d1a1fac22041ef865e047434141e79016099c31a41e5973226120f1c07b053507865058682837b06f413d41df844a20fa0e7c09104ce18d20e3c24b0491070e10e821b08f506f630481e4837317a42f8883e835714cc58041a989c62e320c9c793091613c20c6c12316f905fe0d3818e82db302c167415d975a2ebc11982370d3505365a584d4829703c407087eb0a7610140df88cb0a810526130876c8283179c54b413589161e4c1e585d709e104be3f587930c1a122c2128756825720c430687e705120a441d783d30e5104861e183d30d3d047e2908a98823315dc0bf854880571be4015410d84ca0b92083c49f13c1040614783a6818f20a406340fd905209b2073c82b029e06aa067c7eb0de90336599882c818f20543dc40718dde01c2061c3f30a9103062dc84570a720b1a03fc07f059102fe50783a8813b1a2c14f407583be19fa035c951117d019612f806a8007007403a8003165e019203ac82b02a62182032c01d1056047434c883080a310bc4f5404b8ce624fa024c9cd025612f201ec60513b500ce1af83e91651000e00e8825105601dc4a58003068e2454001803301120074415882500ee252c1a3882d15c20d0407a827b09120a9448b4033803a20ac08e86991061000e00e882b023a000c19780330d0620ba019c01d1056047400188250e3201dc4a581b3031a07fc34880490776270a001c01d10560474019882f05062fbc0198c0513620074412871914460ce441580771296064c5c284cb0fae047451989ab0b8a0f5440c862317320aac0d9882f013a280459b8b3f12ce2e345d082ad07a20a0c12d8c350c1a20b4570862706be14f440a8a830a3e063453689df156200f45d68baf151200fc02586c3046a0cb40718003083601d415a81d7079a014201ecb8516c600f4190884300ca1ab2025c7f3003a20ac41281b300ee2ebc41a89550096025a019c825105a027400e8719105601dc08e860d03662b8437587f3068211dc0c681ff0c4e18ac3bf810700660074415811d0d3100ce01980bf06520074415811d104a06cc03b853d129605740c684210f2a0e8414a873b125a292c15d8043013209ec0638411166902fe32d810111b100ce3bf8ad30cfa0edc019409d803a20ac08e8699106101ce13b83a680cb2c344cf85de80971a7404e403f975a2ebc119823712b500f66028134806b2e145ed8843043e1ab2010c5610ac61a9a00ec03d003a285c010882f006a0fec01e890c806b00f4010882f003a149407e88250d1a202c2da882d0dd6189c1298079006a16ac060811d007e18343f388e110ea012c11e80be809720b40b88627104a11a403280cf019a245c1948a57047e08dc16289f4807f0074292803d101616d401a85ab104a01e401f804b047a030a025c03f006a0084417882d018205c400e8525007a202c2da85ab0dd62094346807901fa20c4412823d01ce0c1c02580730ea1012e4128831037603e4193876100d20dbc381403f806a0084417882d01820074292803d101616d42d586eb104a1a3403c825301fa20c407c882d02e2047441281bb021a0b6c16a82d905ae0b7c0258327023a209401f8141029a04ba025c2b500962664424410d904a20c40dd83270c4e20b40e187610c1e1fdc1b788e700ca096c50e40bf8f2a02fa07fc30f0561030601e801d1016078a039c03f018100d601e801d00e61bac405803501ea05b201ac021105e046408e883103de0c9c2f38c17104a00f400e880b00e6149440a89b10996277c4cf80350fae124c541829b0c4e1f845a580fd0b6a2e1460286e3166e21a443f8623186a043451182f700b229b41b38a8d02961ad459e8b3f12ce2e345cc82ab17420ab41e880ff16222d8c2548b69168620d4366891c823300f44864073823200740a480730d3220c208cc149023e20b408c83e9007a007429285b5024201cc418868d004220bc4058aa90dd6094c07e81e70d9a298423581b9039a0514114860f093e06a20dcc46b007a007429285b50242173408f882d02320fa440584ad023a08ec3468021105e2aa431381b91702071c0eb8657037a19ac3d383f50f0d06a62a9854e8293007401e880b0b6a1494408412f93960924130899a815b1834100407f8292283a01ac339029200d200ec021105e20b4419803d00fe00744dc8283116e181c3f98b9f10b22a945b284ed00e9007603f882d106608441298021105e0d7c2da803d0506181c3f9860d0ea621cc0f0868f0d1623dc4198021104a20b4108808d04a61d4c03f860d105e00f42da835f13160a0c30387f310e601e4124801d0626189c41682530d961b543b3895d0352) (q (ReplayFast.packedGroup 6 0x122c1a080430de103a62298a35144620a45a882f28007000c41640bf8c1a04cc1e3810a817b2ad4056ca9d0201023e153823080e30d04021c0f50849000e0388043010a02fc4188327000624f448b8215015901c641780bf106204741938682808702fc4188043104a000c419801d109a01c456a86b3144220bc0db868d0dde1fac20680e70dba14d2038c0bf106201c40018833017a1654426882f0f9e1fac21b4071800620cc07487cf023a213434686890d961b7400188330d1a010c41287eb1162189c0748477000620cc3e7801d109a010c41287eb081a023c0db887d00e224b2047c085023a213426781ff0a9a037c478808e81d320bc08e80bf10620c9c341409981d214a40b04063935e288c5a8809906f6209453680d500c6143c58681111742052c55a83e5072a2a541008bad079e0b34590409994460262073c8330d1a0a7a031c9af14462d4403140bf8086209408e80031066007405f80f9010a039c426893d03b2285410a86fb05761f9c2d4860d081210943df87cf105e1a0c1948327054a0ebc0ed8729078207e207cc00310661fa402188250d1a103452c40bf80862cbc41240ad851208aa04cc9af067216ca031c829103500d63f08b85150200d2010cb4b0ffa17140d480c6800f1e9c335866f06821edc05680210846001c407845f00c60e0c230408f8efe13441dc89a880f720cc346834101ea0f7203bca2306920cb44c08829017d01a63f08b4c808701dc0d9811d000620cc00e806912ca094c160877d096607fc03d814f127a285410a8043011e0eec04c89c3105e1a0c19388310c1a1f9c492815880f70074034896514460d2408e8a6d03c601ec25981ff04a62e643be8003106601dc4268bc315622a0c24987eb102a2af416c823b01f204a4511834900f6124c55e8b4b102a2a0c59789b1067224a41bd87fd09161e4c0f182d9106604843f082910c8e20bc60284a311d22cdc4c0810304fe0cb454e8ab50202249c60a41299062305c0948327023a1a0a094c82f0f9e11b44e489c307720edc15c853b0bfe07ec59b8b4b144626c419c892906f6260457f87e1170a2d3417b832d14d62ad45d083e5072a2de401a40f9800620cc3f58077002e160414d8b2511ba1654158882e80d303e4034800310661edc03b811d003a12cc4b281ff0dd61e4c52181210c4e180426e838e81f304a400188330d1a01a43f380f903a60a2448a40f9800620cc58380f903de0a243184129800620cc34680690fce186424582510f261bac3068341161e0744094894509d22a6a128c06900060944417832f023a1a0a034c00310661a344188069051209f4417822a80d32454034422b90661fac15840f9823a28da036caff00da26043f0822a80d301a40018831023a03e4417827d11d103e641987eb0d1a13bc1584069823a007425983a90dd6000c419868d106201dc0ff8199033a01a44188327023a1a0a034c82f08ee1f3c263877f13860eec1dc83b7158e27840f4849f051201a412980a303760b7a034c83101f20c9c3b080690fee055414a43bd8fd615745da43b185b60b74252810487532e1408e801d173212cc00188330fd614741d889b1102a2a0c3f08b371696305c418801d156207fc0cc8a2314da0ea41a481e300f620bc602858b0926179c43f8abd0d6a0bdc19c892906f6260419683d102020dcc33a8b79018d0ec631389730bae139423f86ed15090ea63f5851d0476189c37587cf1392270c44483b912c50e8e417847713861dfc1dc81e8859702643a3423196c60b2a115c27f153a29ac115810083532d2c0d48a87029609fc11843998ebe12921c5c51f047508c654e823085a30a0c55d407385a201ca1a3c28b08320c940e1431b850e0c6c1d342e3961a0d1a165c3d102032c44165810085272ad453583988463225c149422d846208b2149c297156a0e2c1d34101862e0a4c080422d872a0b8c60a85e704590e862ec847287332e8454a83e507290b8e16882e2872b210444d8297074e0a3c18b8319028225ea1c5c389051d0b8e14b831705c50bbe614814105dd0e061c08a6a87132c4418b41418282301214cc7dd053101fe03f87dc870f06443ee4381930201be2b7806e86f32e641b9432d865a052a1b9c20502962e841f0436f8dd629fa1b6c7e105c90cd65a58a8706690d9e10b88aa855f0abc41241118222187a1b1c411092106a65a581a8869f105c44f8390868f044430f8ba0866b1f8408143338fc20812196cb8514d50a1649682b908fe15c2039c317050a01ca18dc27712f60c6213fcb99060908ce296827e835f0c5c13b410d81c208ca009c333035e0432006c00d002501fe290807f023d064622984cb03210c666178b9a852730b41494285985a0a1218bcc2d17350c366058c1a850f30d41434297986a0a5a183cc350f550aae5b682aa860b1d2c15542f78c460aaa172cb6d1105092e55c87ec840b2c8c5c7414d840a053211ac517046906f60de8830806700cc41941fd8fe6092a08cc1fd1065035608c882680a318b4028407180e2209202cc3b1104a26c44ef8058802f004400b40b181aa02c216cc3d702ad0b5e1ed815685ab11542a2427f84fe09ea167c3190bf62242164c8330d261c5420942c7958e2702158c8330a3a2fca157c3c506690ab645984a505710a7e41987eb0a3a096a0e4c1c904b1) (ReplayFast.packedGroup 6 0x147410689fb095a03643cf88f9041102d655680b500060f2c2eb8833009e11b404284ad024a048c47c8209142902d6448818b09720d2c1898855016a0b74282410593622d441258abd02ae082c541815b047603a433b837b0b8a1ff41558a6d10362c344cf8a87029a0cb41e881048153094c41987eb0f9e000c236851d010a12b40928123142a0fac21b80e7061a2b7414486dd0572265418380a911660eec14a84c914e2067c1d2420b8f9e11dc001846d0a3a02140d6820d13f61fbc0be84ad01b21e7c186855b0aae21ba104c9db01ce00240fa844f0ffe089a0f0c82d03bb20cc28e88250fd61034071804f08da247c4ed86f90bae09e423b8085127a003410a820f05621aac24d8a0b051206c415c834b17de01220ebc08504a61e441a68b4483432a04047417782ee0c940c688330a4a073c079858308f222d20bbc4a9106602141788325031a149441285cf142e003459986350022049437d81e1116a0bf4417828911c613143e78bfb0826168c40388010a0213f44ca84eb0b22100c0bb864f084d05e614485e082c322e4548827a82ab14ec0bc41378d1a08fa08cc82f0efe20bc23b87cf0b6a12a429280b100ce1e7c4f088f1074604dc45c85ff058e082c0aa84e080cf094c042855f00cd019610f8832807720cc1958153010a0464141803b06b608a4032883c828301cc44d8141063505464a7822f0659049e042864d127a07640068697041e1bec34f85a9124a0f3420888250c96062416540d9824604940428a14800320b437787e70d1a12b406c8123024a02141f58001057a05440d0836317c90366417832f0efe0364076890e8003049440f800081e70fac04640dd875603ca04cc309063a0c0a009c0850a6e0bd4416868d10620c940c688250dde0f9c04c8831064a004c416808502e209f414081e10606084c0a8805f00ba27740d28a030822097c49a899b046e18ec0934099905e1f3c23b877f06aa12b406e80ed0d9a1b7436d842b0132058445c83750a5227043e38731054e082204cc3e70d1a20c43e784770efe08643bf83e710620c940c6882d04a612b409280ed07d6026413e828103c20c0c02f82a281331dfc23b87cf0d1a20c419f809904b20a340ee80d903ae0d4a10cc6c70c2614ac04c40dd905e1dfc41283e70dde20c425680ed01ba0a3441784770f9e20c412c81dd03ae1cbc09382e704a222e206ec82f0efe11dc3e78a0b04320af406e4355905e1f3c04285370c9a0be40ff82890b320e8c2fa8ac686a7049c3b882e6869f004c04281530422251c0d2823916fe277210cc825105e094c04284ad024a282c1f582bd00be017445c8219076a10445fd82570bf10cfe41787cf01320af42958a0b0d8d026641787cf013104165c28a6b1742305c418837910860412176c9010ab224aa082c39502020c846128c2712fe0bb408240ad929e2ad405643398a3a1fac11d88250bae1bbc5cb8542817b2bfc4c080bc865f18ac5f24327904a14743f586ef052a10bc157406180c2212405181ff147d037606e816084a303643b840bd82060cb413f80bc80db26043fe827f00da3094613897f05da041440a82508633062c1a5823910aa14145f582dd893e0eec04d42ad905e09f400188b302e20ab415c82dd01be20341b28beb014100263f1879900110c363f586eb0d1a17fc0e880cf161d0c1e1448477132a130c264871f05590bbe24f8a2e85c71ddc28084c285b72bec4124263905e292427b869a83bf098c0ef42cd880a0354355404b809624b20e8c5ff10bd02b6056883082db175c1cc81d081eb14744968aac8113186404480f504f503ce0b6830d11360c6418383a705de14ba056cc170159014e41885070952173c1a285b50a2e07f4243840d046a03cc02985730af2180c3c588030a1a20fa019c833051620bc55d81250246061c01940f3895220c428b85c9073203ca163c5f705cd03ce418848b01e50b060db87ee83c72a141e583290b0a2082076c3b909fe24ec0f140db905e12a441a8105077213fc07684c105b6036a15bc5b50a4a1a343f5881108662f3a153c4030fc614a4253861508ee20c414589e30e92183c3b786af0b2216e427e85c711e90a9641488251362277c00f4271877209c2056c82f180a179c056415b8ca2037c0ad41b3805206ca14dc83307d20d7c01983530715094654e894f156a0e544148a9510360b8a0aec47f0ca205742eb8ae484632da44b0820081e7255c533401f950628d4511801e81df101411d8acf1311030e15c892d0185038e07980ef01c6175c1424219858e09ea100c19902261ea4014892e83f711fc4b985d7081a244c04041ef8fd622c20f1c3b91761076e2eb89ac83a720c4192827d02a60d7c1ba835515da08640f041d1868a0ae20e6c5c30bd506ce497818a82bb15d406f89ec80eb09f439c858902ba1192000ca0b0002073403a8be482b31f84535414f8f260d3c15b412f891614742eb84870dde13c41df83bc825314742eb84870dde0d141de411d965e20942bb840504760cfc320410b9066049409183e915a2187202ac51d0476175c20686ef155a22c42a185730af201544ca83bf07720f8c22c838d037222b41bb40f98a3a20143ff88d7104a10343778aad1432112402a86c90f4503ae37586270fd6147411d836f06821834561812f0ba21da407585388087)))) (q (q (ReplayFast.packedGroup 6 0x92c21a84330dae016402688e3154620bc1eb8157007e001c0c1883100061724419851d1016240c21986d7086a013441785e7146a288c1a48829141e1f7450b85b516f2092c14c8815133e016455183d702ae3014471882513be26c460b81eb169602145cc8acb105a2e141b482530ef6006c59b86b50fc2036c57f82ab011e2e84535898114da0cea01fcabb166e1f8457f801f1302040c418882f0bce301460b85b517320c144168b8501b6068201ac51d0fd608ec21188890ba2009c3d1401f904a277c4d88a6d0675006e417830f03aa006c02b4007800628d451183491052283c14c8ab1005a2af41eb8157003e04d44d88b51007e001c01a800701b220b201ac82d16961ff403087e1166e26040818b99060a2f0c41987e9010a0cb455a83e5024e2a0c08e8291180a08b4558881514da00d2030c48b1066233458b86f10d2e224411588c0808f176422b4007803e20cc1d086190f26122c3f4851d0f6e0d04038807b0c1a1a34375830d161e118c3c087ff17be04dc33289950eca089422b883f000e03aa020c00309161e4c25681cd0246049441983a10c32094c1f588330fd214741a0807b0c1a1d4c3468071161e1ffc3ab8bdf0cca118c0ef403f946a288c5a88ab1069220a45078a6d00dd007e00f882c805b0d2450787dd14da25e2010c825123e011c02784a713b5007e0018a3514460d244148a0f05322ac4010883104fa010455d8b370b162d2c3f0887f003e30142f38c170fba28cc55e806b00062ac460b88310042179c00f8c0504fa010455d8b370bc2018434183231122024c04283d310661fac28e8a23146a1a3401f868302e220c413e80850586257411d860f03120834326816502c6065c0558a490ea2071c01683ea807f22242ba847f13da00fc3e48021106209f40208abb166e2d2c5588003146a288c1a48829141e1f7460b85e7003e30145198abd15fe0a642c587e110fe2e645368b850d6a0aac031808e80d72f0c05e8a6d15620d2450787c900dd018e1c08ba080c328d451183491052283c14c858b16961f8443f88330fd614743ee8825135e013c2eb83cb081a2d444cf84f10266038c12584850bfe2af416d89c5178627a405e404184a6049409183eb0ea6000c256801f180a20cc3f58831004209f4558851d146a288c1a48829141e2d2c0428a150d1a011c4ef83d500821f84203887f009629b45118a35133e1f245c287e1166e2e6441885e704fa305c1a48829141e1f745a58979157a2bfc35a82ab00de2604535832d17420f44047810107620de435680c7072e2a0c4d881e303b6108a025c12502460fac4ae823b0c1e03146034041810a049409183eb000620cc2568a15008e071c0b8827d061e07543cd830304c6065c0d3818f009603fc02082b3028a2c2a025c003095a22cc41980470d1a094c092812307d61d4c3f5851d010a169456e87ff100a07440258253010a0b342a4849f0559011e34687eb104a09e448f804f0bae07d40ed88b104ea276a00fc021106209f40238abb166e2d2c5588003146a288c1a48829141e1f7400f8a33157a2bfc3e482990b161f8443f88330f9e094c3f58c170a3a02142f083d3029a1c94252806110661f3c3f5851d0d1a0b34444406197862c7410a87e1166e20cc3e7846d0fd62e64558851d10522d2c40a8a6d059a01bc5af898113de040c13f840b065a126c55a82b904ba0e541dc89c303fe19345418034803f00844188047182e2ac40018a3514460d244148a0f0fba26bc5a8824b157a2d2c13e8abb166e2bfc14c83d702ae2094419804f08da247c4ed8bc30a3a1fac20680e3133e0f2c2eb87e10f9e2e6440a80850d0617840ee893d03b222440fc84f1042a0a7430785ff0d56287c4e28165003e27a4541833505562e1403140479066011c091812508da0214412891f009e276c50a4021800628d451183491052283c60b810507aa02d441987eb173220bc3e78831156214743ee8815010a20b45c2825307a60084023882c804328cc4488abd0626055c0548a83047605740a682890e2a178417c8093064601ac5e18091029201b4129882f08ee300c0018a3514460d244148a0f010a02dc0308a6d149e1f24037802080db26c45a880e906f629b42e28c03105e305c4188b4b004201b46128c27166e0ba418a81ed0875039e15c85ff03e6275a035c8330a3a1fac11d846d01ce0c343ff88050db20ae41e188b30cbe24ac33c867b081601aa0a6c8330f7e10dc34b893c815320c44488313010a0f4c12988330fd620bc3e78477000611b428e81bb02ca058c32681ff033a21543cf8505093e156c2ae85570776026c16f80a90512178405584f10c1e0f2430540a9906620bc3e783a2808f20cc092808502462854346800308da0c343f587cf0a3a10dc2568253059a02a40238306820b2ac40018a3514460d244148a0f0fba26bc5a8824b05322af41eb815710662094027882f08da247c4ed8bc30a3a1fac20680e3133e1be413c847718062d2c042882d170a094c49e800d042a083c15886ab0936282c14481b1138a095c5f789e900c21ff42e28a6d149e0e5c0d440b5800628d451183491052283c41781e107aa277c41987eb17321f3c6018831156214743ee8b4b102a02144168b85020a094c0f088330f9e11dc28e80850bae02d400183cb0bae20cc02787cf08da) (q (ReplayFast.packedGroup 6 0x1c04282111279002641686270dd6000c00481eb0952145c00388310516007c3ce80210006001c418828b003e00243ce81eb0a2e061c02b8081047500860138041042208ec1b0802c803f007c31386eb000600240f585c90a2e001c418828b10161a343f581191206074412786cd037e00fc01a401f905a008c3758003001207ac25485c90a2e001c418828b1016008434687eb120610d436d82b703a220bc168804b003d008e00380b9010a08444ee88310516026437580090b6a000c254879d007a071c135802311222fbc18a803700620da42f1836b087500c62da84a913ca0c54042821113ba09ac0e380b90516026428b8547007210ec0c082388047021410889dd04d6071c01980b90516026412a85b50952145c0c38185030608e4594845505aa0d743d082ef107a068c2bd81c1115d0026004882c803721040a04009800e021457080070422094c566800910620a2c3ce80850046006c02a84ab094e29cc313804d00a2001c0188063094e12ac53980e101e20354061806117bd018e4808888809b209416d85d7079607ec302804d0d090186302892a80b3209448f82db07961b6c27340558036008c003821104a62b34004883105161e740428003007a189c01380510c4e001c1088253159a00c4016804080a30da41b085e304760dac1b88891038e178417c809312b606cc5af404192c62222016c253159a08ec3fb87f10fbe192402a882e80372d2c0018a35144620a40168ab1157a20540048831000e29b41a48a0f05161e74541892906f61ff41088253159a2e6414c83d702ae305c28f851b0a32229c0288939162a0d74255892b105e300c00d86050ce2103420285d1104a26c45c289df008201a417b8b3708460a944c0867500ee05644cf897f06e621141e880fd162201ca011c0070422094c566800910620a2c3ce8085000612b401e805100b20b142ba81db135a06dc1c781ff0fde1dec0b981c507fe0ad4050809f0046127c3218a7508220d8445f4059895a01440038831051600243ce821104a62b34091812500ae0a6c11d882f0fe21f7c1b0805588ee15dc04280d500aa15243cf82ef02fa0b8c2dd80c080af189c1088253159a00fc211893080ab15dc0bd854880a3000c0038831051600243ce821104a62b3401e89df169628d45118829005a2ac455e881514da0d245078a8312520dec3fe8b9905320f5c0ab8c17010a147c4538939162a0d744178c0300aa0844145840d00a2006a02ac9b116a2206c5868335150e09fc0208b370d5a1f843bf833306e603b44cf8ba100aa2e645a584390692283c494837b16a2206c5868a8702a20f4441a8b850642037202ac38f058226b2020c371042208e414580850132071c23e895b02fd00f6108882504f2247c2eb83cb081a07ec21786db0dae006c020804d132a0ae41c9813f090a00f42e8404d837e0d844ce40418bfe07dc053401b93fe1ec43c440099062002400d882c8063021406f81b28037001c0428ae1000e08441298acd0fd614741458085000600844a1801b0082000c003828b003614743f580850042250c11d868d0422094c56680b915760be44ee889117de20bc18a87cf02ba0c6407383c305da033c3078143066e219c01880af013e041c04d404185ea189c02089c702ba17642e184db09b21f2c59340418c4e0bd428e87eb0476222401a87990f1a136c26b86e10bf9006e28e80030fd6001c0428021128608ec346821104a62b34313802703a20ae411e81b2801320b4003808515c2001c0918125082a094c5668003095a1fac28e88310516021434680210c4e074400d823b00820bd4346800900a9010601f82c50aea26b41c788bf036e07fc20887ef0ef60cdc0e283ff056a190c01180a4807f12b4418828b003f222415c84c901d9006e003824f02a6082c4174007800628d451183491052283c3ee801b026a26c45a8824b0532205401f805915460f5c0ab8007095217240c983c90f26255c419843f03d62d2c5cc8235106a18840a3830d180a2f0c0308b3715fe0b9454e899f003e2604081832d156a08b454a8ba1170a29aa01fc82d0036010406c401b905a001c418801b007e01343f08b4b166e000c51a8a23069220a450782990fba20cc519886910fe2e645e181eb0b6a20541298057136201645518aff00c61a5c34986950ea62e1408c86b504fa0aac03384a9016222e4119406781b602b2031c0071062006c01f804d166e2d2c0018a3514460d244148a0f0fba20cc519881500ae26c402c8aa30fc20a64434887f1786305c03185e700d620cc3f5800303d616d4254851d05fe11dc3e7877f0592096c2628067016209ec09687e5100214042a6840b01862544374849a80d7301405e899f003d018e41987eb0b6a12a428e882f02321dfc12d84c500ce1ba437b88010a0225442a64027804e22ca02cca3514462d441a48829141e29b42b740578fd614740428003009e1be408c827d00ae1a5c49e40578df210340f584a90b92126c3558057095217240d88285004e045a02bc44f15be121425b888c804f009c076404d90661fac00181eb0b6a12a40428b1708ce224434b86fb06260c3c41784770f9e04b446280e6807f20b409181250036021450a401b9062000c00381eb0b9220cc28e8a3514460d244148a0f05321f745a58815142e202c5bc8903133e) (ReplayFast.packedGroup 6 0x2cbc2eb848b068a13c425484ad09560ca41aa4001800600145978085000e0bc4192818d001609b4341812500020332005c10d105e022c11589470da60c4c2568bfb02d90016002847f0aea001c4188325031a002c002800710620c940c68013104a0064341812501e620b200cc7eb010a001c178851d106220bc3e78019000e0014009882510620c940c6812501e620b200cc6d316d622d2005c83305162c6c20a800b081e20945b3882c80271fac28e840d01c500160038005002600140038831001200645b3882c8033021400382f1000a20c4192818d105e08ac14488b5024a03cc416401390662d9c4164009800e0c940c68683024a03cc4164005800e20c419280050d0600640038831064a001434184ad04fa09b42478ba301da049441285d7010a0bc4416800903a62d140f780f480131fac042800705e21474412840d0bae20c4192818d105a094c0bb83eb142a2f1c00980088033042c4164009837e150a002c831000e0214417801f000628d44d7838708a6044c4148a2316a2092c14c88151062001c192818d024a00240058a8305e62a8c1eb8833128e0c4c20a882f08ee12b46018825081a175c5cc8085105a2e141298bc714da2e5c40d8835167a20645d98019166e0d444cf894f07a200145588187030616d417082ef05a900164d78b511036300c4178825182e20c4586811117422d8c00d8b110642226c4218287079e0e9c00281ae803f1b4c45a88330512147417887eb17e500660038085064a06340928833082a2774132825f0516251c189811308ee12b410b809906ce05cc50581f1012a017c3b5895b00720dfc25f805b0fdd002e419815304dd0026417811308ee12b400c8831105e002c004882c8033001c4188947062620942068085105a2d140eb8339069e004a004c51d0fd608ec042800705e208ac1448325053e2eac09288250bae063412983eb142a002456e80f8801720bc0928113000e20c4192818d010a20b40bb8a150026002609281c907da282c15e8326800f001c00580090f26122c25189b480170064412800b0012001c26f883315fa08c200cc00b0aea002400381130006297c00c848680170024003811300160c443c9848b09460bea005c82f0016299200cc51f0b2e0cf2005c82f0012001c0898085033200a4045800b106624944128afd105e1e4c24587f30f0227c43ae840505720484416400b80121fa428e8007105e022c3c9848b022602140cc80290f021d74446812110590026416801f000e044c2988009170a002a004c0070012009400f891f15fa2da2005c007106227dc0018a35105e002c129801f0422001c0048025123e101c57e8007001200940898085033200a41e58253003e08442b3840d088620c41458517014a0eec00c81130bc10066461865f09a600ac33486ed0c0a1a8c1fe8109120d002e4d88387010a066400f8009004a247c2298a33102a2bf45418211004229b44948aa30d6a2cdc5a58aff04a61f84005886910fe101c4ef8c03182e267c00c83d90a120bac59e898104fe29ac0a583d1112e0a1c1d38277062e2c4401183c3106a2d8c5cc8ba08047094c00f8211159a001c41880230516044c2f040238cbe19bc41a81e48043094c00f8211159a001c41881130012009448f840715fa0a2c28b87eb047617845af401f8006007c00481ea803f20b400f80071062044c1888890803f001c0018021022620cc004882f0a2e1fac11d87cf05fe02140cc802907a6007c0a6862913de0a241cf840b0bc2168445980c88043001c0048025123e20c40898199010a2244188882f17f2059c09e81d88013001c0428009040220c4004882d000e044c448828b10e20c8c04287a90a3e14dc0cc802915c208442f088890aee08ec2b689d3090a0d6402c8195038e0c2a00fc3d3029a05e45af4009801220b200ac981003d00264198085000e1ea428f89b70a6e20c4089819904a6002400a862704862244059813b014900560038085136e000c0cc883113ee14dc3d4851f106600240da8113032a00a44e387eb04762e643f08b4b15622cdc51a88151506002c2c5887f182e00540cd844500ea22240158bc31362114c1c38a6d092624a455e837b13022e1400f4015800602140038199106227dc29b87a90a3e20cc00482530fd608ec0898029138e1f845a58ab1166e28d440a8a830016162c43f8c17105e300c3bf80150dd61be43a98bc313621a5c2298387045629b42498929157a0dec35f80bc803f1f845d986b5129e0a4a00ac25308462d7c2e88329114617fc250899507720f8c0688015014a00bc09d8ac9060100263f5823b022600a44e3882504f21be41be81ab081a2ab42bc80090c522244064813b08b60292004c6f9079600ac49b84a10f32111426b84cd0772116422b838d105e1e1439640078006002409a88250f26122c00387f30c1a007c28b85c9095207ac4ab888d0cd220b41298211080e2b34332401f905a007c004860d000604d44128793000e02141298211159a101c1d9866500422b84336866b0f2612b40928123004612943b48391008e0e3a011c3410f4e18343f98793047e108c3458a73080a0e7438885ad1669008634f81210fe61e4c245894301de18041cc81b3105e07fc58a838f09b224ba00fc009000e007c4168007010a084449e401f86820222004c82d0012))) (q (ReplayFast.packedGroup 6 0xf2c0fc8870801309f402e400590462cb401e87530765000e000882b095216d40358013000220ac0018429079610b425486f90bda16d4002803300b200643bf8477098a011426684d30bfe072a002c01d000220ac00184a911520f2c37c8429085a26ec03388308007009c411808704a6018c12280050dee00ac0018001003a288c4148a6d0059000e001882f000220ac2da801d09522eb45d780090446088435e86c30b820e1450682a8800700ac60280050002021c00e8b99178628d451183491052283c14c87d70f92092c5578abd05b22d2c3fe836d153a000c4cf8823003a20944ef89b1000220a45118aaf146a29b41cb4003980a1f845a58335150e0cb455a806500821f84411820500061ab2020cba1152a08b2015c005000220ac043882304a600744128b991786277c4d88a3514460d244148a0f05321f5c3e4824b155e2af416c820316960b8400c80b1008e09844cf83bb106a305c4f480a30ffa0db406588bd005629b41cb402b8fc2208c5a58335150e0cb455a83e5112e00ac18b8841152a2e8410280030d590016000882b010e208c1298063048a2cb4002805905c20064058804c800b0004415801d000a20c45cc8bc3146a288c41487c90b6a080c4178c0504fa036c0208a9d00ca2ad44a7807714da00b203bc01d00022abc51a8a23069220a450787d70f92092c55e8b850b89018e41180011056021c00e88251732277c4d88a3514460d244148a0f05321f5c3e4824b155e2af416c8203169601dc00c899f106a27a43fe836d00c629b41cb4077800220ac00e86fb000a20c45cc8bc3146a288c3e485b5040620bc602827d01b6010454e8065156a253c00e8001155e28d451183491052283c3eb87c904962af45c285c514da00b2031cbc30fc22d2c19a8a87065a2ad41f288231732094c5e180011056080c3f082e1003202c40238261077620d460b80a3019622f444b802b062e210454a8ba1170a29aa026c4770066000441585b50952018c026827b01f605bc24d857e80eb0c3c1814041973200740008a3514460d244148a0f05321f5c1258aaf157a0b645c28bb2800b000441582030f2600fc00289ef02de0ecc0204005800a20ca032cc05105e20c460b85e700c9019e000882b085200741e588a9085a12a437c89bb182e10c45e18b4b155e019c5368a3514460d244148a0f12f22af43e4806f0ffa20bc13e85e705ae16d41018c050fc2036c5cc82e5153a225c015831716222ad44a78b850b89019644b8389005500261c780088037038400d40138026208a015c06500560a5a003c823000e20ca039c82f02c220ca038cb671045015e000805680db00043e1883280d700041d64069800204e2032c065074d0006000882280cf29b4413801d146a0e6a032c28f005500be017883280c71fac4194061817e20ca02fc1e71065013e027883280bb04ac419405b819e20ca02cc4c71065015e289883280ab12744194053823620ca028c2d31065013607b883280970bc44194049918a20ca023c55f106501165e5883280872bdc41940418c8a20ca01fc619106500f629d8832807715f441940398e2a20ca01bc70d106500d638b883280671f3c4194031918e20ca017c1ab15bd004641285cf02e9003e007801110f100b65c98a35155e1f24037402b9046004c413402995be2b8c13d40279046002c4134025822a020c4e7402390460004413401d803a208a00acb4b0029008659b8aaf0532162c3ee882f0bce30144bc8abd0b7a2ecc54e8897052e0e9c147831716222ad44a786b506a209b40378a230f91005659b887f0029007e194882310620bf400684c9022a2b2200ec001003a20aa009c013105a000441588250b9e002c28b8ae1010e298a00dc0e50efe09c200cc3b905c1004e005807915c220b2005c001121900265d68baf106a1ae436080ed07721e140dc4007800220ac25485b50b620902002c60d0cb60f2430c87e702a9000e37d86eb08cd00060038009104a00044198b6710590006000800700122094092812301e620b2000c003000a186428e8007001220941338001073220bc27d87f3091602143508613001600244168825000a001c0e7808d087a083c00c400b812e01f420583cd037a12ac27a4009800200141cc882f09f615d42458007010a175c59781fd00261034243883302be146c141832b034a08a41ab803b043a086c0e18a0b066206cc495895b013a0932000c007000220cc0048b67105900260008833000a001c4128b2f05420d1c004891b14ca20ba004c001106600144128b2f00120a0c1a1882c801320b404280011066000c0028825054200241a5882f08ee2cbc0038347065610342eb87f30916094c5a2821100ca09245e38053013a097c29e864d02d605a44ad893900ba0c7c1448aab05fa1c2c15d804913fe2232004c82f000620942eb80011066001404284ad024a048c33e8345082a20b441285d70fe6094c5a28bc7013a276c15782468003001c000800b000a00244168043039d006604281ad12da0114326400b810a001c1788005105e1c341158b67105900060008003000a2094597851d090e175c04282f10916002c0018005165e021417884ad024a048c0948b331059002e350812f09e20efc1de882d0df618d2000c82500020014086808505e21fcc417870d160a0ae400183bf000a) (q (ReplayFast.packedGroup 5 0x7401a80330952209c00f80170012053a00ec01d104d009e41680271046099c03c8634806b20b40138823104a01e4133863480630004413402f9786009a016c02d0002209a004c82300122892016c82d005a01a4413402d904600b4412882b00f200c40018826805b208c415882d006a00b403c80310006209a016c82b005a00bc48f403580d2209a019c005083900be002802e804300140104031800a017a016c005009d00ae00280568053001402a4025800a012a011c0050895007e002806c803300145fb4017800a00fa00ac0050075004e00280388023001401b400f800a00d2006c0050065002e00280308013001446b8832800f17b4002c82d104600140058826800b00140388003104d00164118023105620945a283cb010e13ca001c82d1046000c009802704a6003441780071026003c03c80111062014c09080050012004c0138003001a001c417831105f5004641783111121003e00e8003001a20bc0098027000e000441585b509520c442f688250796173c50986e508521be44dd883104fa0bea003c82304a600044158115021e0fac0038b1d1625003600980590026003c069800d0f2600540308824801b003c0138003104620c40068001142620aa006c825001a00042da882a801b005c0068010802f004c00f8001105612d4314877f00920edc13489bc802b009c00980011056208c03c82530f26249435d8261104a2cb41e48b2b0489004600b82ce801f004c0198001105600640088027001e004c596882304a6000c03c8029001e084c00c80011056004c1308c171062000c41183cd079600941f58ac90ec60052014c0290df200ac15f83eb004a02ec31a402b800220ac2e7882304f62b7c204844300862142014c00f0002000c415801304c220c4109820f059e006460b8014802320941e585cf0df2004406b80510dfa09cc15c801f8002006c415400f9046009c1298b1d001d0056411801d146a267c3e980271732000c03c8001155e01fc08f8a6d12f22af41ed8253178620ac00987e1002a004c00080471055005642880cb002a004c000804910550056098806f003625545c28014801f208c01382530ea60064000882b002609844188003104a0f2c4af800e802300a4412400f9046003c000882b003a003449e8ac9010e21c4194801080330004415801304c220c4411802704a6000c2ff8669003217dc2ff80011056004c13080270006084c10785fb003e083c00182130bf6004c59685f70bfe000441582611062208c03c83d311220c4c188807300b5007e41283cb0b9e1be40998813003e01cc2148ae280331d4c00785d1080e00342ee88251592) (ReplayFast.packedGroup 3 0x104e000c000882b000e002c0048005105e209c00685b508ee006c3bf81e8800f0024000882b000a20bc4138007001a008a004c001105600d42e78005105e0a24008800f002620c456f83250b3600542da8826800300044134005801220c44138001105609f419284a9000a00044158bab10e203b41018834800b2e145cc8827000229b400e8a35004e26bc0c880091062305c1928005005e09f451a807510520082002c823005a209c000882b006a002441884a9064a09f42e7800d175621c426282e1016212ec2da802b005210a40128019000a081a004c009006220aa004c82d006a173c254862f0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000090a0000080a0001000000004000800084004000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000090a0000080a0001000000004000800084004000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000090a0000080a0001000000004000800084004000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 86, 91, 107, 122, 156, 173, 175, 183, 205, 207, 212, 215, 234] 0x4000090a0000080a0001000000004000800084004000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
