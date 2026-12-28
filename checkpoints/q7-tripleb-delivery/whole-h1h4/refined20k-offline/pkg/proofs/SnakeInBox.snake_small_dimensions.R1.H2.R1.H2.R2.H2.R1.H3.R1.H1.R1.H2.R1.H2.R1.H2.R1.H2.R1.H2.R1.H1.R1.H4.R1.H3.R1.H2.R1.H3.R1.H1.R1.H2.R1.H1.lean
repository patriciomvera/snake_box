import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc157b2f4)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xf75e725a)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdd5b3364)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x1578fe))) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x134838)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x122894)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x150870))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x103e00260)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe7dc838e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x11a62d26e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc8589310)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xfedf625e)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe35bf24e)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x124898)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x109e0c416)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb8569236)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x12263d272)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2744d81d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc4d82302)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe05b9370)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x11161b434)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x123896)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x106e06262)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12a824)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0xb4561234)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x11e635270)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1be2844f81f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121812)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x19224444809) (leaf 0x1308b0)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722c454889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xe5dc4250)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1a233c668cb)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x116e2626c)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c62ac51883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1558fa))) (.fork (.fork (leaf 0x16224447889) (leaf 0x10ce12266)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744d895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc357f23c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xf95eb25a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2b452825) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdf5b736c)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45a899) (leaf 0x2b3))) (.fork (.fork (leaf 0x13625c49883) (leaf 0x110619430)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e891) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c336)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1422741081d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x105603262)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe9dcc252)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xffdf825e)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe45c124e)) (leaf 0x1de37c678cb))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14e29451883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd95ab248)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ae0e41a)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0xba56d236)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x13a8c4)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457831) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf225c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12789e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de39c578a7)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1358ba)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1528f4))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xeddd4254)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xde17c27847) (leaf 0xb6565234)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x139842)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x102dfe260)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdc5b1360)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a224446889) (leaf 0x10de14266)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xf55e3258)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744d81d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11e88c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xf85e925a)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144681286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdedb624c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc5a839) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x13625449883) (leaf 0x10fe18268)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd159b244)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722d459895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x19626c45883) (leaf 0x131832)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1298a2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x120890)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xff5f725e)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe3dc024e)) (leaf 0x1de33c658c7))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844e821) (leaf 0x13e675282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd85a9248)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d418)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc578ab) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf05d9256)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0xb956b236)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x12363f272)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11f88e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf03de)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x2bf))) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd4da2246)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x132834)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xecdd2254)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5563234)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcd593242)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19226444809) (leaf 0x1025fd260)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22e454889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba36c6a8d3)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x11762744c)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb035e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x14224446889) (leaf 0x10d613266)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c460881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xf45e1258)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744d88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc3d802fe)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xfadee25c)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xdfdb836e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x110e1a432)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd2d9e33a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xda19416825)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x105e04406)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc5588f) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xeadce252)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1388c0)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x19222424809)) (.fork (leaf 0x1762d459893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x13224444809) (leaf 0x1005f93f0)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x1458da))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x128820)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c678c7)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x13683c)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c629c51883) (leaf 0x142854))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12581a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c440871)) (.fork (leaf 0x16e29c4b837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1338b6)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc78881)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xf25dd256)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xbc5712e0)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x125643274)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2544681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758730c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc48831) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe24e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17e2ec578ab)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2c45788f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xee5d53a8)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x15623445883) (leaf 0x1035ff260)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdcdb2362)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a228448889) (leaf 0x10e615266)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12d82a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc05792f0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11e80c)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x5a034)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xf7de825a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x143856))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12681c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x12e25449883) (leaf 0x1348b8)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd0d9a244)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x103e003fe)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x129822)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xb0d5a2b2)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x120810)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe35bf37c)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x114621440)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227448821) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd7da8248)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xea1942a845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x10a60d264)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149862))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb8d6a236)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x122e3e272)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11f80e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf025c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe0dba24c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x111e1c268)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd45a1246)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722d452895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x107607262)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x108a0f) (leaf 0x12a8a4)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb4d62234)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x121892)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x15226444809) (leaf 0x101dfc260)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22c454889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe65c5250)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x11762726c)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c62cc51883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdbdb024a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a224447889) (leaf 0x10ce12422)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0xbdd742e6)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc357f2fc)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x12e8ac)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xdfdb824c)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a839) (leaf 0x2b5))) (.fork (.fork (leaf 0x16625c49883) (leaf 0x110e1a268)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd259d338)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc52895) (leaf 0x151872))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x105e04262)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xea5cd252)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xb2d5e2ba)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x138840)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcad8e240)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15222414809)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xe45c1380)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1be35c678c7)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x115623444)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd9dac248)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20238440861)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x133836)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023fc7e881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbbd702de)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x124e42274)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc758723e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe25bd24e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc568ab)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x11361f26a)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844e899) (leaf 0x141852))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xd5da4346)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x10960b264)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xee5d5254)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb6d66234)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1398c2)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 6 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x13623445883) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe75c7250)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc6d8d3)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdcdb224a)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x16228448889) (leaf 0x10de14426)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xf5de4258)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0xbfd782ee)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x128649276)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba15422815) (leaf 0xc2d7e23c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x5d03a)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xf8dea25a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdf5b724c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a8a9) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a625449883) (leaf 0x110619268)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e899) (leaf 0x140850))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe95cb252)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x11be3026e)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc9d8c240)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722a453889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe3dc037e)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba354668c5)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd8daa248)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc53837) (leaf 0x154878))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x10ae0e264)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf0dda256)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0xb9d6c236)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x13a844)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc658523e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12781e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x63e))) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x13583a)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd55a3246)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2d452895) (leaf 0x152874))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1328b4)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc5382f) (leaf 0x148860))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xed5d3254)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5d64234)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(finish h)⟩⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcdd94242)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1025fd3f8)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x117e2826c)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b124a)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15687c))) (.fork (.fork (leaf 0x16224446889) (leaf 0x10d613424)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x20238460881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xf4de2258)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d88a)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a26c4681d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc4581300)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xfb5ef25c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe05b924c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d454839) (leaf 0x2b9))) (.fork (.fork (leaf 0x16626c49883) (leaf 0x11161b268)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e821) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x123816)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x106605262)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2c4578ab) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x11a804)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcbd9031e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x15224444809) (leaf 0x130830)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1288a0)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1368bc)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1662ac51883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12589a)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15587a))) (.fork (.fork (leaf 0x14224447889) (leaf 0x10c611266)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc70881)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12c828)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbcd722e2)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x125643484)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744681d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc7d8830e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c457831) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x20220438861) (leaf 0xfe5f525e)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x148689510))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124818)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x153876))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c264)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb7d68236)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122814)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728e3)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x1378be)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdd5b324a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x10e615428)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x12d8aa)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1e08a81fc832f04541b881fd032e1a521e2c6410d650f0e132896304cd0f063c58791121207ac11343b3832e07f21d7c1a903f90eb65c0816317050eae35a89b10d6505e60bc890686830d044844399921a0dcc15a417582ea241a1c9c9050a76230c2b743918e0e079a1c7c53b1221017e02f83c112090e363c183eb08450e2e0fe83710c761aea016c90b04c209a4016828303f50e2616382c909f10e1e39d81930e810e16105853308f611d21c1c89f110d0dfe24c84f886fb191439d437b8e8626bc3a0437991821ba439d43778b0e0dc21bac6b7135a1aea1b9c7c10f86079a1b8c6c70d8207f21b7c1ef03d61cec1b6c8c112210d6e18482de86970c2c4688904867f1d2419f43458482089c1a1c1f503ee07921a0c3310e2e0cfe3a681fc867b12643e184748677140c4cc84fc867302c405981fa866f22cc44f82e4866b1b9c37581e68667095c3a487448663242438981970e2d0cbe0f681e903c907c60f981f103c90cb66c38d9684f309e45f2432b84f22f8a194c27917c10c9e13c8bde864b09e45ee422d845a2bea191c22d15f10c861168af6863f08b457a431d845a2bca122c24515d90c5e1228aea862b09145744313848a2b9a188c24515c9091e1238ace860b091c5664303848e2b2a17dc24715910be61238ac685ef002c55f42f1851229a2171c28914cd0b6e1448a6485af0a2453142d584b6291a135c26b146d0b461358a3484ef09dc514428d84ee289a124ca19051a092450542cd851a281a0e4c8fd03910b0644f83a90ac90ad648688c10c8e2012159c239044d0aae281897d0a010aa616282d1121a0a2e249850084f32f640008bda84bf0154027425d947e2904128c3ab1205091e561820b158909165708ae301ab127c250890501aa243211fcad1129e2b4a116caef04222bc203fc3ed00fe241a04ccaaf155a25245414093952e024c54c400b80162aa454b8a990142002c13e82891552026452c8a6914f6002c144825b155202645558a8f15222a0c53b8a670552295a050ca6d128e29ba04cca99152e293c49d8a5080170aac04c828914d609f452e8279149a09ac51e80a1047e09141238251045a002c6ca8d931399002e00589da845b08b44f4425184ba27ca123c251140109161238a10847f08fc51040a184be28ba04cc28904fa096c135827714fe2a045368a6f14d2296452d8a4f14a2292451b8a29013209241228a09141628144fc80a113ed026650c8a13142a026414542ab851209f412d8a93152a2a0c1478a7b14d2296c154ca47147e24dc520428f950629b44a08a6e851b0a344fa820313ed0a3612289f8851710cc480428994be083c530427d84b609e4525425b84fa0a2412d8249048a286c50e8a151412282c50289f9013e27da144c277145509f61358a3884f309e413b825f145909e61358a3a84ef288c0018a2484d728c41028a3284bf08fc12d8a1e847f091c11f8a0e848f094412389fe84a3097412889f084bb097412f8d931b22272a12fc00b13b1097611689e684b708fc1248a0c847f091c11f89fc848f094412389ee84a3094412d8d911b1e272212dc00b13ad094611689e4849308fc12289fa847f091c11f89ec848f091c1248d8f1b1a271a124c00b13a9091e11689e2848b08fc4f58245048e362c6c489c2848f002c4e84245845a277a11fc23f048a36346c589c4848b002c4e9423f93c208b647e89dc801723e44e74009801225cc0054223801225c4005421f801225bc005421b801225b40054213801225ac0054007801225840054005800a24b40034211800a24ac003420f800a24a40034003800a249c003400180022494001420b8002248c00142058002248400142038002247c00141fd91fe23ec48c41fb91fa23e448b41e791f623fc48a41e591f223f448941e1801623dc00441d3801623d400441cf801623cc00441cd801623c400441c591ce002a0d7c8d3001506ae42e800a8353197400341a58cb6001a0cec659000d066e32b8006832f195400341938c9e001a0c6c64d000d060e325800682fb186400141718c2a000a0b6c613000505ae307800282c3182c001415d8c12000a0acc6010015055e25a800682ab12cc00341538962001a0a8c4af000d05162568006826f12ac0034131894e001a096c4a5000d048e2398002824311b4001411b88d6000a08cc4690005045e1ea8006822b0f4c003411387a2001a087c3cf000d04361e6800682130f240034107878a001a082c3c3000d040e1c4800281df0e0c00140e586fe001a06ec37d000d03661bd800681af0de400340d386ea001a068c373000d033e1b88006818f0dbc00340c586da001a061c3450005028e19f800281430cec001409f8672000a04ec007066e001204dc007066a001204bc0070666001204ac00706620012047c007065e0012041c007065a001203bc00306560002038c00306520002031c003064e0002030c003064a000202bc00306460002026c00306420002025c3110011012616a8008808b073c0024043839a001201bc1a9000100ce06c8004805b035c0024029818a0002012c0c30001008e03180048043012c000401f8092000200ec0250001006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1c3034215842a2422307c0010c35086e10d88608c1b201c486460b901e2432304c8091219087e10f88d48c0b001432f4603900a243218cc80d1219088e11183188b8f171c48345c38b86241a300c20f07ad17f638c89088bef1c5448441ad800206b22f8c71712110e06001838084c309844854217842e242210cc219121117ae102804e8bc7080c01345df84d2242a132c2651215098e131890a84cf099c48540478006011a150c2a1121d176614d890e853f0a7c487429d853a243a23ac20b08e9056e0ad8904834f001c0d345cb8546243a2e4c8891221171644689108013002447445c1910a24422dec5c9120d156e2ad89028b77223c48845b7911624422dac8871221029e0538900814b0294480459985c224420bdc17b120d10fe21f8900888708141ca443d8886240221cc439120110ee21d89008637172c4834303887a240216dc5c5120d09de2e089068143002418d406d860601b455b8099155a2abc55c844f12022a6454e8a8704ee29b403f8a6e80db166416d8a99152e028416d8a970b3201b413b8a8914e20b5c2a4825d05a20a342b282cd140624c450240a195062a1c050827680db29b40368a6e8b63325c2458c988b5f241c2e1899d0b8d122648183a9113e12242ad407980f601e40f245ab8baa0ea421345a38c8e0de2287cb2f0a1e2cc2055c0ab12010d1e101866506ce0d1a145c5070515168619d84dd0a1607f22cfc2a1121d15962b28a1685b70b6c55042f585ea35722cec2f51ab5166616d8aa284bb097452145498a92294a2c6c9030b02157a0f1cc4703c631222c3cb810b0a2e0a2bcc90f055e0a64150456f992e1d3c64c456b8a3a04cc0fe8569800a07ea2b3cbbf03322ef2217cb8f17222e045c18b7512be2db2200cc470d92312217bc56f12090b8e112893f045d0b562f985c085930fdc2e0429990a20b24486428f837a2422144c2c7053109f644c8895123909ee3a587471239096e37486ed048f0d6c488424585e60982119c233049a08ba0cfc2cf01c20a920ccc5f7120e06640cf89050bfa24020a0c1430282079211fc49d09f1087610e874f121108b648582ad04c1024e13d890c8123080c1a3400b847e159c116824504d62b7c12382e305aa002c12d827d05122afc5568ac114da0a3c0488a6f155e10045204091948e296c0498a6f14da2abc5568a4f14a202442178900812729a452b8a6714fa2a3c0498aa485ab0b5453b82f701322a2a171c2f701320b8c5478aa700162b022b3c0eb161108fe58d8b190ace08fc585456784d62b6c18b8323060b03ac583426b860a159c16d8aa704d60b8c5484567957a0b6c5508a9715322aec557894b15590b6e1358a8d15160a3c13bc24914e509ae12482d514f1092616d85670ad209ac13b8565049115a612e8a448acf152452a456594260dac50a45599796001c5e64557980a001460343fb87f62404665825719990fee66587ad19990ac64858d2d056234ba17ac90b07f6356417a8d5687f70fec488454f9aee088c6bc42f19afe00246c042e385aa29f4178854904fa296216ac2e30a9e097416a454f8a92295a075cafd15fe03ac487454d97ee19245fc454b920a12742f685768a93293c02f8a508a8f2ab4557854588c611740fe4393920a12742f683928a87083c0fd453f8f121e1448e453d8b0215fc1b844f7800206d40d644f58ac2240a279c829101d13c636881fc89df240c44f855c81cb13f426e80e503f913b626d858907911396388890889c7156448144dd89f204b427e44db8b1a16441b844d98bf6125c27c44d797022e0c2ca890289ab243c16282a285eb0bd448544d1920210f425984cf889207f2266c6470e89132648782b701c60a6a25fc90b055e098225bc283050a07ea25ac7ad120112ce480843d020e10e2258c713121112be17982e8895b1d141d7873a8957116c48e44a98a2e2472158c2b1121d129e06583c2894b0a6c48744a392160a14065826682d32e040b48b8289430e7c21143918e120e4224fc66703cd123e412848d903e2472243c9070bb6121a1fdcd571ab20fec450890889171d643aa81fc890f241c25d83dd0be60f4a242c81d10462472241cb35169511fe4bd844288fb240c1d4890888f318a40fe447391821c0432284718e8a261c39f40ad815a2402237c9070976172a236c90f058a1152235c71b121111a6323884f0755115e1638454832f1d144c48742821f043c0cb842085530b3c15444558532243a229cd410436350a0bbc95b02ed0ebe08483ae88a334446898829105607f2057c0af120111060fe86290e3510d63ce837a8153240449c80a8883f22244d2888e877f08a44b3822480bf017c1df8900883b31a463f421399ae084c66c44139ac6104a20bc96905c90b4e2bc890483970b4c0e543df87be35b2209c3df1ad5103e25c84990709103617982e68813202c4864407887e25e422041bf837e242a1d9c90d100e2704405410f821e0ecc0fe43f191820fc21ecc3d907290ece1d9819d0d290f5646583d48767043c1d944039a220a1c68943fb9aae0bf46ac43f58d7a25f435d43f18c8e1cea1efcd67043e35a21edc49d10090f461e8890087ab12742b743cd8e060f321e9c5c5134a172a1e8c439131610ea1e7c9010be60f7421c43c18f060f021e6c70103cd0f2e089814503f90f2636186c51239)) (q (ReplayFast.packedGroup 6 0x17aa3b2cca5196d1d6612989008877017c21d4755858a172a0e3c1c70359067631d8745033a1af2024c04912351d461b881fd0e9f18ec35e4743847a089a39bcd091a311cd612982e2843b08740fd47338d1a12d41ef8627060a104c178427f84fe246a398c1df05c51cb62c081fc8e5712e425e81e68e532d7c5ba469f8d3e243a392c3a108850f1e1b48468870f24041de8741070e0f1c21f471f8b020edc2ba434992021e9c1a4471b8002079a38cc33f03fa18ec3a2434992020ef41b4843882f70e742214175920e05d44a8817a81230d240484717920a12442bf85768e2b10f44c38302888324241a0833f074e1102389c351089210a2388c33f03fa18a42fe470d921e039c385c90f055e1292384c901088e0ed421f419f855e067a37fc78b06aa0ea42f084228df30e842ae42a7857e0a9c2e546f3920a12741de88cb05ed1b862ed86e085fb22cc17e89088daf156c08684f48da71b5c369891c8ddf111c1d184268dab174c237459580de01cc0f244f189e2163c2c986d489e3162c2c985950b1e13c448e46d58daa07f2371c4950aed1b8625d85cc8dbf0a6414e445781c2115a36ec299058a1aca36dc4c701ce09da368c84f047d1aee1a680908d5f131426181e68d5b131c2ec46a981c60792286c8490a1a13f2072c6b30d6e063407246a5869e0242351c1fd06e218f435e46a1855a1a7e2ec89550b951a6e0d981ac81bf00ac03980df0bc5103620689108d2f04fc09e81e48d2b06dc0d6468f85e60ba217ec2fd1215092e1f7844282fb092c3c6890882db05f40b686028c43241c25d85d30b79135615684d48c3733c4683432799ca330c1934619993a32ba168c2d11919185e6398c8c8c2b31cc6434591989a31822b5cc23186d15666118c3c8aaf15642ab4567970e2e722b2cb871745158e5ad8b708a9f2d6c5bb431d863a2d2a075c0eb164d15365878b26864b03ac5904313961e2c82168c2d10c4231d2168c2d10c36318a168c2d10c32313a168c2d10ace30e2168c54d05a20c4c1928bee8a9b153461242d18a9e0b4430b8bb48a9f152430a8b9e8a93114c2c88b8888a70f642b28b7287b30f642b18b5c87b30c742a78b4c863b0c4418e8b36862303ac1888b2284bf081400981f104bd03ae17a80eb1621009e101803f004d0c5e28a812b0ad50be6381839d040a14d41dc83d88493092418b428d84922a74146854915690bd612482f908a62a7a158c2b105e9189631282f48c570ac4315468d8c4a18aa345cd0f1a3d1a266868d1e8d0b343c68e467b9a1a347233bcceb19f919c66758cfa8cbf32ec195465d992a32aa32dcc931955196664a8ca88caf324c654465598d23202329cc4318ad19466228c568c9f311462c464d864230ba13ccba904f1192e5d582788c6f2dfc5c9463596fa2e4a319cb7f172918be5a98b668017002c5a1432380162d0218bca9d05f1092618b824914e90c5e5388a8885e335bc17843059ade35d2036c06d16550b360368b28801701b40058b2c84d70b34589406d8c5e0c14191831700da09ac56e462f859a2c5a316c2cd16290bc66b982f087bf35941ef42f59aaa0bd2315cd5305e916766a8859c8c4f353c2ce42b19a560ac2312cd29056113ce69384f2896b349427943fb9a4612d2195ccc906550ca666383288427331410983fb19a1084e1098cdc8c43317c30dcc4b0c3330d42b3c54d18410c865fa8320863f2fcc18f431597e20c522abcbed0625153619285670aae2fac2a68bfa8aaf155c60445679826305213ccbbb04f10bee5dc82fa85af2edc16b455997660b42192c617064a15645d88567178115662ac8bce8c2f2e6c30acb850b232dbc2b2cb590ac72d242a7cb33063b2c7c188c0eb16190be6559828c81d71524075831d06222b5455882f881d703ac58045499536114e5388a8484bb281412e432d94060972178c32d05e2153c6be42f185e23612196c32d08a6153c6bd445385e2360a158c4531a7e0ac469a445388a63522279c4f31a7a0ac469944f388a6351a25ac4b51a760ac469844b588a63512195c32b07f63352195c21319c10ca619483fb19a50ca61098cde864f0c9c1fd8cce864f084c66d432186420c9c2a68c02864f155c60843219826307218fc31f0642153460043218aae303a18fcc1318350c5618a831f0a9a2ffa18fc55718190c566098c1886270c4c18a854d17f90c562ab8c0a8627304c60b427984f20c4c2b38bc8862715645eb42fb86560bec2b38bc685f715645ea42d786520b5c2b38bc485af15645e942d1864e0b442b38bc285a315645e842cd859a0c840368ad906290b360758b04851b0a3418f831305f62b5a146c0eb1605097616b854904ba0b4414682cd0ac912a669b82991a71129e3a5874709520cfa185c30906161334486439b921a18f42794395800219ac321861a851f08141cd839484d3242c451889f051e09a212bc4a704ae12d2253c7650455013e102806500ba013a164c90711c60b22173c91105e60b9a142c90b050a129a250c3e309410cf6105833c86b70d6c48845619206158c4c1856087af0e9c10785910ec20f5a172c2e5122102a605480ac87870f0c485440f8f86103a1e9c3d3120d184e16f89108c230b9c48845778aee24122b9c5731209157e2af89028abb157448146078ac6240a2bac575120915c62b88904800f) (q (ReplayFast.packedGroup 6 0x2e045c18b7916da257c5b543218aae0c82195c32b06410c56195867085af0b5c18a42cd859a2cf233bc06d167d0c8640c8676863f206467c4281863e0a041908c30914f0c7c61648a1863e30aa194ccb906510f8603f83e112010c3e468830f120917962f2890287f301fc1fc890090bf018c42f47bf8f7e2432399c6f11141134648385f30e65019e04784d08057019c015485790ae172a409c66110251fde3fb890e88af115c48746a18daa241a125c52d0742092a25ec6a1121d0a8e14c82a284bf003412f434f869e12f241cc2971071203e407890889ab1354487454d86ae15322b8c571120916ee46085ba914b227c2db48a3918a16da450c8e3108122761a8869c913711ec2ad489987d617b429d86e0912f0ab42ec477591c61dd244accb70651224e1b484f8911f1ba44628740911b1ba4488488b8a1613fa444c0d9018e140a443c253046122162ab867090ff0c4418e8483024e2c72110c2210ade242243ec901015624cc057481b9942084e40d8cb304251f1e28587c68443325c1108c9881772abc55680bb089e240243ac5ef12011d966478765065121be201845112191866623896518910c9e30c832690c3241c25d85ed0b79127e334849e8d6f1e841b486b68e9f1e643a746fd8efe1dd22bac90704ee26342de45738aea265c2b942fd85fa240a0bdc525077605ea1f2c3e5073a149437e485f866a1c9242ec90516d6161c42dcb7517151f7e68c84b4875b1f7c484416982d20eb448d48598926213c27d899d09fd141e28384910a010f561ea89048dfb1bf41dd8442885f2e442178b6b16e9101e2038900897b12f41a348539702163c5c1482d86e620b2032c06500ce079241cc287052a24340fd88291071214640c8cf6874b0e940fe40a787fe0ff40f340a5814a24f4053484b85320b1448688c10c15211e4848219126a085a17bc5ef05ed1826486860b1332182201dc03b0151210e2ea83a908452106297889f112120fe29d88c3112120f644f855a9073000c0fe439380be0e4a41bc13109fd20d6322860e90671e642344831920e14bc2e985ae905f213c15a44cd8f321332333c1e706e61914333860e8fa31f44483482d918222423e8c5ed0c410336066890a89531004628413b895204ec4824133920e01d43e8412b965e2cc4095813303f5133e22384ce86070da418146a5816a02dc48d42e192220bcc17044c1865e1d0a1b2c3f309820d9435243ed80fa01fc18d417382e60fb418d478f8f0e1e3c48e48239212227c3f047f1837e14a430747dd90921b143d1478992121f742fb468b920e0fac47185ae865b242c196868a8e670f7418d465f865a1e22316c32d0e65189619686248aaf1fc432f432799c61fc419343fb865a0fea109c7f104250d5e1ab862c8a930a042ab431585020c5212ec35704ba15245d1431f85020c7a326c2810c990b361ab82cc84d70d5c13540eb84ba0d5c075406d86ae01b2229c35704ba114a192c25d06ae0c9240fc25d06ae15245ce431d86ae097418e431186ae097418842f586ae097417a409986ae097404c43d986ae09741ec8b768c5f002c31742d186ae0a0412e82d08d1b0cb434642b1865a0ac2315c32d0c5513ce19684f2896b0cb425a467799c619da338cce30ce10ca63f8832886571fc465e832a9037338c673481999c633a2318c3e307ce079a0dfc631037e2422186c30d058609540d180a085ab0b54483481781ce243a406c90903ce203431184b081e703cc07a81e4902b10bc5aa8b5e89a3240404a835d09a1163e2c9858f03f9204e32187ae901f17dc4d385f0901b1bd437b81e69017240403580aa8fbf1dfc3ef480986d2213c3594807918a20161db873e889f2abc2278aac8ff329b41f08a6e8fef0adc07385d88feb19b43c0c7990ee9078e0f18c3b183e309a2b8c571133e0bda294c6610cca079a254c52912050c8e3d48799077d002e1ab83230016049c58e400b859a002a1abc90b15a20334569432d8952243a12ec25d06ae0cb2140c2810f0224223f8ccc10f2232fa388c71112111fae2878b0a8fd321fc43a86028fcf1ae426e83708c73187431c860e8e3f1c7c482402b807e00aa2f1c8c511a21842015c02b0bc51f9621f80c708711c4e22483510e261f8e4bf84248fc3242431887df875212c23eec98108d51f6e48081fd06be13423ecc2c705491f5e3238810828b156c0a2855e8fab011411081fa87a324041de83d08fa70bac17447d1920e061407381788f9f243c07387cd855e17623e5c50709220aaa3e4c30905d11f1e28381fc833b1cec0ce8745021207f2345cd0b0d161ccc2aecd191a36100c67f8d04851b341468a4249920615744c9855e8133092404c828c8f8b309c61d4127965e049c59847bf89260c640aa85008f7b1d341da87408f7733cc68247b9860a0bc2067c23f093a033a3dbcb2f0a3a2cc23dacb5716bd1ece48284910a02054c16947b1920a12442bb81530a01043608b810d0be11ebe311860e8f5b0abc48547a38d6e26ac35c479f8262055c1d9479598de31da3c9cb2f0a2a2cc23c4c90d1a02100c33d8d091a321cca3c0cbe7037e2fa2140cbe70c622fa213fc28104fd1df63a281090e751de65c0858f1705033e06785008ee315f43b846e3920a15fc371477788ea079a3b9c15109e91dc62c1891c8edf323c652476b80a2) (ReplayFast.packedGroup 6 0x29448046d38da61af24dac3bf101d26be48881eb123d16165c085851705266e486863f133500262fa8008935b241c29d88609353125c23a45dd8f4e17724d3c28b03fa0d742d0499f8bbe099417e8408933720a430649998c7e11c24cac907122e23f2402c74d1009260629c8980932722e448e498b921a124c4158318930f20a43024837963a20da069c0d3084d08d61278235045126163c8877f044d26061dd8818906f0c9441b495987ba0fac4ac497f8b0a07ea49dc2b10b3a24ea41bc4830fd601fa3d5c7ab0011147628a851d03f910f60a9883680cf133c033835d130e10f24bdcb81171525e606380d909f925de19f871c92eb093c1144973913e240a271c15309c50436198810d03f925c63c5880c8fa70c043e9496f818e10824b6c821104e24724b5c47703f925a635c897b0d79253e41481fc8d9f1b3c0fe492b8c8e24aa17fc91105d60bfc30846cd8b0215fc3b886cd03f924ee1ef84130f7124ae3d383bd11961cf2313c627082521fe17582ef1235207e17e82608ddb24ec495407f927601fc43f41798dda253c0bc432d929e0cb232fc94f0cbd18b64a7862c8b231bb42c8425d80fe24ec12e46558dda195220ec6ed083903ae03f80ea88a701fc49d8452864b01fc192467780fe24ec40f431d80fe24ec18e431180fe0c4204cc07f0131120e49d848287b324ec03f83d88c5f24ec317400b9276002c5a98b6885a31bb449d807f0cee0b421efc94f07bd104e4a7841292cf1bb4632496592762d424b1c93b169d25863768c6688ff0d341a3443f920217bc267847f087d1a9e2ef826d0c21182e1b086a70d560cfc0cb44ed8c8e182a1bbc4ed06ee0f224afc9110c2225742cc438d88460e341fc822492b70f74267842c92b324041298224928b05141a048d1866224f2396c227128a08ba1e5c331079500be2bf872c804f00bc03d80268fb7036427f45618abe158417e88d0881303342ad404b921a124c025840902a2138a384c079044904c648083dd0f4e1c243ed404b8262055c204404984ca0124130804b04c9255648b86a08acb158c022c56504f100ce022803303f5254648886f11149186630c8c32929f253c4868d5f119a35824a7cd5f061e3582376cc5b129e316c3768c5c929f24240f78c5c92972dec217494992061b043638371128f0e8c4a1c93d127d250635785f30b9924fe213897508551d661fc83dd0eb20efa3b9c1570ee516162c2816712090f2e2a985ab0846034c1e5493d8ab60f2c2af4921921218a4490493b968a04ec5a34939921e0adc34f4815920a2db45bc8814926f244417981eb0b310b8648881eb05c124d64288d08926719ac33681e68d5303a435449318ace1522497c90b037a0bcc2ef492d86ce1ae20d2c63d0d7106360c681a50c1124ae03f812b017621fa494cb8102ca2e0a0c2c16716aa2e0c5af885a82eb241c0ca807d02e901a60ca80e7030a01a40bf4193832606a43044927921a18fc30481a908e122ae129806b04511fe63c18791045d0bd617a807f94da29bc3fc807f1201066e5b08b7511a9060e0c1819b0c1104ee09d88ab120d24961b487a70d7d248e4508c3e924324243c583a909c9247e17982e112ba184248cc23d00d608aa48bc52b0a5a079a48ac90909ca26d42fb42f585ea02642278a98922724243bd846a91ff0adc14e466f8cde19cc2114319881226bc18c424d849a08dc11446f381d2038c1a146bb920a17ec37943e986ce0fa435d48fd920e17542d748fb920e14bc2d748f984f22e2c5d042fb8192098216bc909075223c213cc67705ad05e633b855716f609e45c7864d174a194c17d841d1142195c61f888518a619ec63381790c59152633b854891ef19dc17d464b8cee192a47ac67704f123ce48582f30bbd23c6484889f096114ce48183a90a6523be3d080e491db243c14fc2af053d23ae3c58355084523a6488889f0dd217221c1c9110de20e0a3dacb8f085e161c3da48bf922214ec46f88bf0b6d222e1b0888a8b1f163c48148e78926144428048e5921e0adc07385d88f6724143d989890f611d2631d8749032d23763bc890291af0da42f984dc8db3311c36c8c4891ab2e345aa856291a7243c15b86ac86930d242fd89008fa319b41b386b28dab148448385ed0fa2264436a48b199fe09c468047559a22344c41588b088db243c3aa895308d9234606682608f7b025404d87108bbb1ef438c45d18ba2177448e48cf86c2142c27e43a5874a2422464c671094910e61dc8438874b0e941a0483f91c620fa43ec05b10f90a3e1d8828e917b173c2f385bc9177126c23a48b785fa0bcc2e248b586a2108222cc45908be114233bcbaf0bca2eb2036c67700da22cc592406d80da2cf2459cb2f1662256458e48b19a2220e468948af87ce1aea40bc9030a5e227c1d480cd0baa156a3a1c1eb0e8519c640b86ad120d14c62f685fb0ce2241a118c231048608dc48d41c3838606b216fc5210a5e14c44828911061207ac16f425f8cd20242015c0e900550196032825e915714c448143ef87de0fcc0f34819873e110a39ec73b13661cf2338c07d120114ce481889f0bc214cc44d417998f634646478d09194a225442841779616153459c8b3b024e2c741894075920e01d40c2890702ee05e231bc33f03fa18fc3a24633847208ba1e8c9010f4e0f422abc6370c66)))) (q (q (ReplayFast.packedGroup 6 0x148404989610a6d024e38b890500a2246417987a90bc62862028c9b706e2283a027c06b058a0abc14c8369078e1e9c2f9824b0756192431d86410d5e235c1c480d508fe0c240498743136e07f43a880030a52176425b81ad009e082c074805088ff092c1b487a707561904357890509b211fa028c05103c9287648582af143a0b14480836905321e9c1d586410c7617cc07288d70261287648380e70bb11a9e17e889f0d4d25fe31889f0818303045574345856e13242ec80e906890f1e3d383c68877191c3d38808806b0adc01a4439808a25fc12e41d586d212ca072c5f309861abc1f78438806b00d40ea404f85c61ea403a85f306d20eac324863b0c8206b435780e511ae13f429481fd01b2082c50e8595027e013c21d85ea943b0b8c3d48369075619240d681e501d217643ec40e58be61e9c1b480e4915f0d9c4574a1b8d52176250cc71f0ea126de1d389b6941f1e8c3c58a0e8f670fe403583488c17023c0334537920a17b433085290d5e14dc24b84f90f66182a3b8c77109e9285e6508328942b01ac443444b8be6112a03ac90701ce01d2509c8a7187d284609f804e8d730d8435c4989875217540a24717920a12442bf87168ea30dc43a883610f451dde357877685a726241694a0f86c21102506c079110d282e24e80cf0a0214440fe4a098a9e066a11fc6af047e079a2cbc1450b36165c1554a07827e0d6a11fc3670bda08fa3bac7990ee913b648688c109d9281618282f08d17241c29785d50d15280e249860c92f7241c29085ed06350e7e1cf84b081a7034c4bd4a0192f207f238bc2d313121c5a23fc9610c6211fc0f3451390ba2712288c5110a2624721a6c78b069a210a402c9ab100918061d383b70c0127fe04c8a9913fb175426849fb81320c4a4fccc3f13ef314c4b249f5990618524f9c1eb13cf08e439649e18686091a4a1c35112850f4648083690bf60f424e9cc1f13a50126024890a85730ae448549dd99223292097cb2f025e2cc24e9c5590802272a4e6c3fd016d2606137899e816b02c405a80b313b9244e3bd891311ab260c2fe41298252069a0c2c81704c1034e5b6890501a6061446a496187c62602325c9cd165d1476597851d16610f2e484855107950196009801500c90a06325828091eb23d4140464d8c9619321efc8f50c990c161ef83048cab258432a49bb92c231f24b2c96118f50b36166896480db01b44b248f7974e23da4b1cb3b12c50326064890a92b3279c488491f87f22562473c9e1120d217e4e989068fe326ec483475987d61d62034c13900d119a648f891087d319a41f447bd813a1ef23ecc2af12151b56026885e8a9301c403b87f08a73038415787d8828f04ec0a343658daa241a0e4c66506c900ce32481c88047008c019448f891e1522148c1eb123102de3bd8780809302d405b86a5009221fc148826287ab241429c83bb0bda0f5201dc901016600ea412c5e711cd0706480825300d604fc09e81e5035a076c0e0804901510d66412821e85ef126c17b409186b202422a2c4210f7a15124b6c96d1a2527c63c58843069a245a17bc905077a0bda4f7cca51906323a4bbc78b084619bc1a8897693db07040d640bf817e21fa33bc6770a9127ae12088aa937f26fc68848219042344a463cb97138915c648288cb0bda15c22e6c5ed0a421732004c8c7001125365c580448957344468988271a26114422c88210955066e4a6819a93d3320c645406792020254033427983d60aca12ec25d04f1279e17981f112bd279636383610d7d16462c887bc8f57055430645ff8bfe1eaa064c91105e6257c06482608c67120c2a74435812e10d2247cb550ced032606481f0889b07ac319444b86c613e218cc44b099e1134249848f063124ee25a83fb1275278e48288cb077a17ec2b8c49d0ae105de0bb896287af0f5c1e449e187ba26ea4efc5ed0ae9197e428865e857309fc15c49dd816e242c43f802c929b25fc5c541d5848207522cec3df0b391ade1b886b6857321fc1314185890600140c2812a817b2abc05e8aac84c7242c2ef894d04c5088e17e82f30961062e15c82ef0486062c1114049921602d405b804906711a7631486c10d39030655680bf0181276e17e82f311a1206640c81e689df227c488415782a2055c27749d981b2031c27d497f8b0e2db22a1cd111a26114414b82950a8505960b2897e889f2a0c5858901152e113c03f40d396da2e2c46a80d310a5273e5b68b0b171623543bc854700fd159e2a4856712cf2e045c1885302ce05942b446ed863e34220c0c18102fd1b665418b0b139e120c00286ec8d9f311c62486d90d9d034e3db84828197034c21140498196012241cc82b107112a6254896693af30ec4e549d5974a23da4e9c5210baa171a4e8cb3912c5273e5418b0b090601fc3c98546939b0c5c59849cb98a2259a4dfc9bf1a2527262418b60912717cc44947b98906158a2cec7b907f6104e2ce8412938f31444b38c76938b2e8413c49c389062d845ba40c18182246a39bc67b10a21cdc31649bf852a0a5c0fd48ad867e1d440fe837113561f2e314860489b717b43e5437789b60dda12fc35904bd22a645688a9123926f60f3824b8772092a4ddc5f305aa268416d4591930611022b5c56b0b21149631188348a47148c29281e6886b020c19f83b5086926de3a6880e814b) (q (ReplayFast.packedGroup 6 0x213c49248a38a820cf20dcc64711820cfc3a2402d921607ec0dc802c913b174c41e489b8f320f1243ecca3042520f641e8902872b0ffc1fe837303ce0e441ca46678df6199a42ec90b055e0bee17d890a8beb179c2fa827a853f0b3c14f485b89321dda36bc6d70ee607f241ac8e312bd1ed65af881516f61ed2410c3e104490f661d4878b0e39066e17a8357164a27445b083d90336240a3f2c6af13bd1f6e11e8a148bd317a41e94109820a042440747d38d8e22723bcc09506a2256a21cc453087119de5b686768e8325b468844a18f161282221c90f058e0a82182cc1f06090ec61d884428cab0abc487427d84fa195239cc66b014d0e1e480834b061224141de83868e671aa415b82a48e2f1e2c1aa8420816f198c05b46e18be61b82101c20306e51c4e3c8872c8e130d0c23f46ef883a195a366c241068628521c3c7e5070d1b2e01581e484b30c1c12c80a08d93227c22046b9867e26640fe4383922214bc47183828d4f2444297838d913e0e32339c9110a76228a334c9110a5e229214fc0e1053d0a364868d0108060a3232ac21f12391926295889a8b93110419f88d481e30cd44de40ed81e203b22c6cd21096915ae07088fe8a6f2d7c42d89c48a37153428789d089b30dcc41a40b1920202c443e44af9042344223fc2530e1103b607681e4885f2d545af8a0912050f3e3e08812871b16dc4e085b4871317541f585c286f32e2c47b42f7920a232c17b434d914227e21a2c3e70699013e0278902865b2444471895085330a64487432998a6195218ac9310b0e240a182cc33080215aa178c6cb0d990ae6120872c845708dc127822a84632d7c42e406780ce07f20edc32f13cd070619f851b04f506b629d85c8830b18c447e41798f160b5a0abc8d90bae16f2034c74113561cfa024c90b055e1a7c0244051920e17541f5897a809727fc48340498092241c073890b055e1762024c04912160abc37985d88093012c0bc890b120603540c2804902ae048c29786688093012c02881850f26025c047817912160abc5aa8903053233bc03484a50d5a235c0244069921a191c3cc866308022c2c135806d16c62c7459289d116be2dec217886f1a4233fc06a856f0016155c61983c707ea1f444808a990d9201a404c8b970626275424182810a9e066c32989c5114e30fc6298655035a35343348c6d12ca00d432c8c1f184e30ec4e58c771922329418a867b0c5a34646848851065232846418c8a835b198c471852f139a20b20c2c04b00a22434485890302f2035414c818480932404129890b055e062c16582bf009201ac07481c101521f4c0ed8231035a0644354805d101506163bd86630f32191c4f28441135e238c4608733139a02dc1ff837280a3240c0bc80d50612014409180ef827614bc3094051858a198c48180d5053203bc028417992160abc0bc86f30bb105e648582af1206241429080b50bda05e448688cb0ae20edc14c86630f32191c1b886bf06c21c620bcc90512160a6416286a70cc61e64028875105e6178c38f415792060fac09183ad0c4627c2091c9891205024e1b886b8809f0ea42ea85608097242c02587cf120d012e48582af00961bcc2ec404b92160abc48180930baa0ea43c5804f053205e406a80ef0f7a12c4311804b123e055a025c90307521e2c25886230baa2434323818500960514091897e830b17541d4878b06820d841a884690f520e320bcc5d5121a241405a85710bda148424e88cb076e267c4cd80e503f9055e42189f1128503be48582af135e0bcc0c240e586a22764210409392160abc04986f30bb1024e04981df05c5024e027890d161609ac58e8b251216240c14c83c71532026418989630126035448683c7120201ac48180e5190610046198b0b04d601b44858b5516c62d7c005890d078e24040348b9700d6191c2b78d2119fe32b44818cef011e025c3bc849310de0b8c3a183450f5231b460f846902f20d9c6a683990a5e0ecc2d180ef02ad0396171872d0e861ea43c6844106c211a2049c3c71202241405a857107aa17b429083b706e214dc3a880930f461ea43c5898306c20a4438840d585fa227c4af404f9216039416182bd1216062c50e806b01aa013c48582af0de6176206ac9070266063c06a82b881cb0de448582af01ca1bcc2ec40e58532240c16280e50baa0ea43c5890b0d4e0bc418483050cc219943568917028a156c4bb80cd0c62098408c82f30446251433983610fb61082182c90312160c1409d81450ab61cb402880cd06590c1648184af0c260c1402840e58baa1e2c48083690f4e0f7437783cf07561c4c39c86410e32039446b43798f9e241a196c20d04c10c16297814485e3240c2ea83a91216241405a852112c216341b8899f0a6e0a1c3d183611159035611b8974816b24142f685210e2d013e48582af05860af450e80b500d6062c2b78c83058a10046198403195a2c2c1358b1d164a01b40058b5516c6155c481829919de1a9c0278a9901320c4c4b18b5f16f610bc06a80690e862e5c63689d50502194c20e8657110a0b8c69083450f52093c60f82b9114204bc0c88c3f0906314c2a7819b12ca27146478c27194a30ec44a89cb10a231dc3428c8b1942084c6798d0b065a34646a684b505620c14178841307f634546828d010c8e11a41bc836b00be02ba06ac9050bda) (ReplayFast.packedGroup 6 0x14dc09c8b811706237442988a3059e164c27484e70d6e26ac163811f01be24341a1863d10b60b8a002c13b01f624342028a99013205dc21787af025e09541f580051206101454c809902ee04bc3d783eb0baa04d44854005920a2db429b813903422e045c1892909ae240c5aa8b9711fa162c0a5816716be271446d88e116ea243c0b780e10cc62a0c167884f000a000c01c8125016600c442980a5008e18f43004005909e14dc5c089051706059c481892903f61154002836109e21e8a300c7a90da509fe5aa87b484ab101454c809902ee10bc09787af163a09fc1f589030baa242c09ac90f0f9e0abc338897a825f101454c809902ee10bc3d780fb121a2c2c09d8601163a09fc18985ed093a120c36c8b2f16621e4c3db812f00d604d4481890f13560a64465881f13f2254c37980f9133608ac1128255121621fc1334601921e03842ec82af1215115648289e70a6d101607d840502761aec4864405827604e448189071146131c385890a859f243c167845484ff240c5858177062614dc18b848282df2c2c03f89cf017a15a207dc0fb1355047617a831281f7207c50f8a99013205dc217811d16162c7418986d90f5e131c24187b7120617540b783170a6e25ec2028051027617b40b98b2f01f603e409787930e862424300890f0e86242419f82c30de608ac113824312420bf413f4231846217f250fc81f0276243c07389530ce2228c4814a1d877a11163d3844492a3243c15b8950903f243c2ec82af121508c60df881e801f003c00b823090bf0fac42f4a1987d623f2463c1eb081914de4828b6d02722d545cb853681a7034c4e247af920e2e643d789c48463050411888c68dfb1b9437e42318d2e08c2507cb2513a115964ea88f70f5e2e5a217c90316aa10bc4e2856502722e5a0f2c20b08ea0794504c0cd097d281e46086e9112123b626388ec8af31aa42bc43c58f4e0f140784a03920e17cc2374a0196f22e3a4ebcc330802275a3f0c9090fc21bfc024451f965e2cc428c851f123927fe4ff890e899f133c4e649ff859e15aa4fec7cf1215006e00d8910939b17544e640d181a21af24fcc1fd005e0edc2bd49f58926112a3cac56f0f29105e4888309082d27864f0891081430b2c18380a093db17cc305443996aa10e238ac71512011d4e3a98c9891a3240c48486f1113e23424f3c9290ad2214a4f2c90d1286177a4efc623122d27663e086430a9127361d1893e85430a64150425d86e6006a095c1b113d9011603f8b550ac60bd428d842f1206011412e858510a6001409546498c92240a44bc897121d272e14c89aa937b235c50049a983ce14a4457431796622cbc5c08b830b0a164c18b4245837e0334122890a8e571cac4d449a38b0a268a4dcc90f01ce15e2309c30f1182184a13fc90b04fe099a347c1eb0d1d26de48782ad0b95268e2c38853120a000c49481fa914b0d74285833a87731e9c323877d0e760dc41dc85291149250e4158a028c0300bc19f860103f9223e48688cb0c8e18323fac14105d11ebe09c823192062d5411846bf827614bc1234687920a125c2f6802f05a519b62d8800304391976481889f0752157a316c71f06e115964828b6b0b0e15922e0c05300b217aa221c2af088512fe48581b7097d0fa629487ae842731dc648865d110a19ec4a1862c8037230400d89a30b8103de10989f51945027e1f4809f120e243c07b870b12150d1e1b38468813f0ffc447834711c61bec1ff87f50cda191c3cc8687013e213c35f488f80c201343574805876e1d3446286e9100a223a0ddc90b03f612dc0dd498388b21d024b0c6af1305255e2f6846e92a3243c16382a088f32424235810908f11f6e0f587da91a324241f5877f0baa0ea446885aa92270da4427837e919b242c1578284861f0c3c466890c8bef24240418097067e1ba42fb442d86aa176c216485b8f52077c1d542cd859a2cbc036826b1616255c59843cb8aaa0f2a21cc4391205015e02b885a8b931724484425d8336097218ec2530f52191c1d5419b863a066a3f2c7e5120d0a7e14f890e8ef3023c3bc4093811e024a26cc07109b106160c289068dc30f7437040b78dca02da1c4c389120d22be26288ae914727f4483456b8ad6243a37aca07122117164db890882af055c483417982f22422004c84d001114963738524882f244420b86128b6b24442e289b90b6915ce2b9890485b70b6c483441f883e24420f9c1f312a115de26188a285a724141698576879f1bd41e745bb8dd62582125c6eb0495095e3c88256843b087464b451b8a3605da00dc5bb1221006600d80190255197e4858cef0cbd227623d889c91e3244c48448bd809206fc47843b1917a241a1cbc3970761234606588d09357243c22a89530b95268609d82fd10da166247fc56f18de185243bc357121e23fc5928b1d059e15aa1a5c13b069621dc3094999842216c24c4c7c70555260e24c84fe92ff23043a2496d850e25b20ddc1bb04c5087664c8221043925de31d83aa92eb242c13f83c280ab242411e8055042925b606683c285b70b6c4d082768e7b232c1db873c92b7243c156869e92a3015450841ad9222230c0d649439a323424428889513d2329a492c90707ba23f247fc9d10a1e05da46ac0e7098e241a338c6710bb11ade33186b68eaf0af416186a48ea71d4c3ab891c914b))) (q (ReplayFast.packedGroup 6 0x12c1ab806d00162e5c5b1855711ea27543da89070a5e12ec0258357026a05ba214c8e5120e14bc5cb8b0b04d601b4005890f056e2d545b1855711ea27543da81770ce2012a097c557025d0e5647a839513a90fce4ea88f4825f04bc47a439596ca20521bac09906ad0bee4828b6b0b0e280217bc30f066d095e0058b650aad081e323897e83e706fc27241f185320b1c27c41e5898617cc48941ab92060ea441e405588a60152087ccef0cb222143b2865e820b1d340838068802b243c0d588c1002a0f8c1f3837303ca0f340f381f10c8e0fac4c683f9040e204c48481eb056614a426c81f3109e20bc26f84930f461a0434186990d8e0dc4087873f020e04142104207835616b446083e307ce0dcc2dc81e5079a224417e81e703e20fe44ec80a71216191c2638206814f200424980a6840f0abc2a841f38c8e095c33f83f483cb130c0d5c1e503562424374890f07f226ac024890f1212242c15785d90de626140e7890283cb07940d58533121107961f183e706e606ac48486e91026079a0d5c1f107c60f9c1b983dd12020fac4c688c107f207ac11381ab03ca240c297890f06e607cc0f589030a5e242c17983230c8e04fc02e85c10f9217ac17b82070efa098c41c860883e7241424d81f305f507961e681e713b2242c17982631356213c138898b014d06ae46083e307ce07c448783f9064607941e685290356242a0f2c3e307ce240c297837312160bcc24c890f03ca03a43e64315893220ba17dc84f073107ce485849b055e213c0f942f790d61f242f582510ab6046442787e885430f2448e88450d790a7e062896e83e7242c32383730fae0a1c21441f1923e242c48786f30e15050643688670ae9030e263870a807f00fc05440a78c8e1f04409866112120c8c0ce40a385222422003c5e7000d01961208228802b0194051890f014e00543d481f1121e242c15785d881471c1437d87010dd20f341f789090146213c480831d12310056485890f055e0194323801511821cec0818141018617640f380010d510506460890f1216029c032801503561c2c0a089aa8357191c39d8103109e0abc35980a30356079a0f8c6f305c506ae00086a90bb1029e485890f00ca005446088e307ee0ff41ff8799014e1ce41ca890106e600040d5852f120506ae41682af0d520a840df864705fa0bec2a886cb09260676068819c80cb23043e18541121606ac032890f00ee018c42780570932033415a87d7050e0abc13341ab921e1f0c485864711820fe443388d911be238c2dc85a910f61d0c48481ab055e1a7a0d5c84f09320dfc3eb850106c205540d584ad094e1ea439f82290f2211e20a0c6f30e61042637481fd067e17dc082873e80cb0bf445b8a071211015618a8676802b00541028529021201940fb82e30f5201544848141120210cc2d14141821201940fb82e30f52015448486e91182191c199877d120615dc1b0896a821301940fb82e3028201941fc805503ee0b8c3d4890f044e1e4408489090dd2150417b813f0b46017c2f5890304a2227c2c7813313550506480831d053226aa084c015040a14a200ac10907e62404051806503ee005400982e308fe1ea42344109921601940fb81090f522082084c1410b5216e4433820506e601940fb805512121ba429281e70b46042448181f30e6a0a7c480843303e107ce2bb847706e907c64e5837e828308141b9805512121ba446088411205019610283ff06e6015448486e911c62304420890280ab17443cc86470ba208141ff83730df60fdc48081f3120a20fc17e853b11c6003400981f1002a230439d897f00be1c3c0328141120611d41028667037e015223ac905093617b423a854a8ba30fe40068013098115a605d80bd0ad2151a2a8c90b0542204430182870bbd11d626184750aa216f211fc84f047d167e02487328b2706fc024458f913a240a2c5c9070d5e228a2b5c0e711aa134228dc69f0b961ab414c80ce8a13139448a8791045d13c648782c70ad5136603b83cd09b113a63e783f907a5139e2de89910635135e15780e10b3d122e48083630be61c52068c0d10d65070e3318750836306c40e14483858e167a23dc4c70b3d1156009800d065e0aca227c1e708f61caa0f0c1390d16240a0e9c46d1219073e48486e9104507361d08132800f07840e981cf039a14242e88006888b1e2c3e9442f8916000c3ea44298786033423a81e7079a152420cc5df08230bf4179841e86eb0dc41ba884f06c21a8a1c1c3eb10850cb6488838313820cb2202c37312210e163f18428862704ec45189028607233c4cb888a859f125c1c24255813a163a10ec9110dd219a20d0c1f90dd216620c0c33f0f1104ce4848181009101d603a8b0b0bc2240a03ac51b05ea2a0c2088419121e01d42ea890280eb01d40998199120a0ef40c7c369088906060df84b082df038414d82af1215059e12088aa829724244b985f0826b2c742878a0e825f1ed44ea41258d2e091a08fc18f030103ee15e82c31235037e41b85628167240c29686f8814b266410e40478c8e213c3e840398ea6325a018c64f0ca2186461f400f86062402002c903121e003c0028a97013205dc48087af0be600c400283d0806314dc2c2845507ba182a007c005152e02640bb8b0b120210bc22780030032120c1898b1d07a20384007813b120a) (q (ReplayFast.packedGroup 6 0x188c44f83d9088a0cfa010c903003e0074330870103d6242431181eb1212227c010401f8f9e241c051890d0002029c48180b5055e007c3e4869701db03a42ec40a7855e016637985d8809f12ec26d4021921211140c0401f80c201c403b82fd05e611f4025401d91ca241c00e81bd12121ba40df8001112e1bcc19980a712050076000801d121207ac1798239042a1f3c483801f00c201dc1c888e307d6091200fc227003e01d200ec6e9003a01244d5401d8146243415681e1004212f4338885705e607ac3748001112e26dc027823903d60f8400e85310a0e016424185d1120d01664f9822f12021ea424383870fe9013e1598483120e03d43fa826d125d008644b8143112e235437481e1055a000429d80ed03c2028c48680210dd207dc009889711aa000448185d5009e01e443a84e8809f14ec48185d5055a013c2bf83a9113e261416b8331021a05840ae8003133e12dc084805f00b210fc480898f026104263b588d1044a1ea415180d081db03cc2cf80ed09b6176c43088570bda120c243886710e20c0c2748901100a19040fe861f0211050e073890680431ba400082dd0286008448189850c460b5a0a1c8970286241c374859f0bb60b6409d84890459050e0a180f283c3028c4868897120a0c2423a800105ba1a5c0f0801d12060acc1e083f11212188c16b44758d1e2424374862302f2240a0d5c9030a5e06aa199c66b0efe0fac3ba41099212042419f833308d61e4411440a79212227c46a83a905ae029c4c2872d120217441edc9070a5e228a13bc49510562042122c78308e9029e3c882390961028e1e389010146213c3e0864300020f3c48480a7109e1984321809307b6241c05187c11186127429d881104ee241c00a890311fa0f3c48486610f82190c433887b0b3618e430786d712160abc122427791861f044278643093a204448385ed0a760f3c484801504ee21ec2a4890b05e60a1c13140a7920a0c2448582f30d1e1a5c03d83f10a9223040538811050e098a1f8c06100ee0f321edc0a307b624141848139079e2424347890a87b70f6c24e87c1109e190c4618811037e028c1e7890912160bcc143826287b7198412a40a381461f3c48540a381460fc44838015120614bc47e88670baa1f041478493109e2304321816103060f6c48143f18cc209521edc093128e07f2148c8c307b5028e30087c10c860fc43d480a30f3201c414883e91211028e38386e901450fc64838015109e190c305836107e21f04275828e87e30fc443d88830fd2137c13b43f18f82190c1f8460b909e190c1d543f1909e25fc1f8828f09da124c1d7460192021e9c427890106d2190c1d545f7920e14bc35045d1810203ca2e0c4a70f7202ec3254479909e24b2007c90106d211e400742a5856e0a922d6c2c50b9501be03784c0826b0bd409a8b0a8aa32c742a845a393ee15342c7c619187500ee480825300750e7e48486f7073d15ae2f984bb134d128e4e487eb08a5087e13d821e872b24343068395129d0bd617a89d112c622cc08e402d894600b22b1cb55120623e426b858716da1ee227cc01511f5112e09389d080370f3400d4041808213e20e0c74b0a2207021f9c4c508950bc625c881483870bc4017412f8f32070a03ac90f056e286a025c971121100ae4728b970ac62c74005802b161609ac592804b0aa2274454c8317025e01d448785210ad61c2c485412f96da18d447a89d514022d54036404b91ca158c58e8b9709962d5406d402b8ac62c74005812f11ca2e5c1b283f30ac605bc488804b121e2c742a88a970056242c38580e30d990fce26583f28ac727fc0254099813227444b188b313f504be025812f13fe2c72097c12f13fe012a097c12f11ca2e5c02589eb152e15445aa80da8aa30dd45928963026a090658589fa825f012c4f58a9706ea12e40978b1d13fe012a097cb2513a2258c4fd8b0b024e04d2025c04b121d036e317812e8097012c12080db02de2444113890b0de6225a2a7c4b309720fce2ab881507e50426084890881d70dd4075454d98aa2592292cc551375148e62989ba89e3229c6204031914200c226ccb8d11ed135e5c689c4859b0b345b144cb859a2d92005c2cd001501b60368b62897301b45b244b380da002a03fc07f0a9d129e03f856288a701fc5b042f585ea15321abc2f506ad026604c854c8873025c229419b833610e21e5c55307950496092891084bb0974488444f8a46113a1f4c07707d1126e295868680af01dc02b448391c6226218ac7c30629120626b890e859f12e4167431382720c4a21dc483121d10a642f8906872b250c486428f905e2432049c0830125095e375828e84ab018426c41c98cca22ba0bbc08f04a9012e0bb804b11ca2e5c0e482cd12722c720e4c365072905de02588e5172e2c2c135806d04ae2d9447a89d516aa1ed2025c17711ca012c0e44177953202641ab8177127204d20e4c35702ee10a409a404b80960da43d3852d0a5626a432083ab121e0a6415b85ca8097234c02540db80d62a5c04c835712020fe4472848102ee17cc0e4813512aa0004330859501b610ec4a8890c890301ac54b809906ae01b44728b970f660e5223cc4b3137911d6331878088a71f1c24084ca872b095c1ca44338e0605ea0b7c90f16aa05ba214c877078e13c4486416f91ca241c29784290976) (ReplayFast.packedGroup 6 0x242a0a1c4f1028508260f582090e59026604c8b5f15062dd447c84d702ee19fa233c8e304a60efa232c06d0aad101e5578aad0a8e1194233428d9a0233bc4858c791916180444a89351a3224ec1468cf3103623fc43e42918522079a100ccef112a24d4442890b0c4e080404b8754876b0ed4203464f8956193a34cc25300f20efa327c5f90c4e19943ca876e8ab31aa438542918c8a0a42215c60b126a1562158cb1d15062c2c08e842a8443180444a8cef121633fc3328d11126a262c100414399de242c4848c6d028631dc2fc8c8b110a180444a82b1126a206c3448c97193208842e387630c9e2812315c9f70c5510ae3dc87eb08551a360278b0a80b30adc02c4687921e26ac396820900911a1665681db0c4e31b432d44a3894631da079c0f3112d015605e80548d03348423745c19532063e1ee85f3031d10ae541842b0f71063e1da8447031d10ae3c984a70b82026c2a340a5817a12a405240dd81ba10aa33fc547094d19de191819c884b1d040ad8787084919a6462884f0c8e12741b9881088d30d84191846888cf119c2424667920a243424e884f07aa0e6230cc6591036221430c4665990617e464586010c4d04d61ab81348c6b244446288e8852f132c40a42018d1208042f48d111a26281414b86350ba1197e03f88f88c3f043c48645ad8dca1722279c4f30b5a187a0e1c1c30e9d196e244876e856333bc15842bb9216243c15780e10bb100b648582bb005900ee480806b007518d6336863484d30ab4134465193aa0d32093c127141d193e0e087550fbd187e0e08a048bd7221444a860a856333cc158446f8cae1dbc442846e8b2b16542f542018d12187a0ffc1ff04022174197461999e60c7c303855d0bd21862321c5d114090ac6677890b0c0e157425a81c1140a0ac431ec6890c16100c67f4635903612d4679855c8c5f33cc303462d98661004329462b8ede189e44288950cf624d430fc5e91a32186650284b50ba10c7e18f86848c1f0c7c685460b90a21a12303c8511a1518066488ca68bf3323c32d44b3896618d2005c00b0c69155e25985568bdf002c2ab45e99a961a322e8cd4b0c4d171e6a6868c8b5b353431541c19a9a189a037c7470381004e009806e8037006c4884439813a10e21c1c52d070514c629889068a93152448345a392ae241a221c0e10885167e463891088b31164484401f803e243a2cec5ad121d0a46148890c87d301c41f4405780c6015a2c7c1e90d35139e273890680ff114c03f4315862a24322bcc8d50dbd050e0a1848888a70bd4229456d8baa14ac268435f8bde0f741af45599a3212d467982b1051a1672075c0eb13a101a62b680688a9b107432c44f1983e13c22a4c5cf0bd114c646f85f90b8d02ae3d383aa810f021c05545259616026454c852385f2162a22dc6630e590fee48288cb07f618b2224c31513510d7e1af844914390e0e1f186d484271dfc1c1415b9306116c0ad410f880230cc49183291a02242c2018cef1a9a309c4eb84ab042615bc641810e80a724440f58052837702ec05e81ba870b0d441c24507913e048a27cc00b0aae2d54166434d983e30cc200834c89e3309c4eb44db91f20c94267c0bd0952259a1f8c3dd012e0fc2255c5230b1e1492254caaf08c62ab2222c78b088a032a0d2c371034a07f2244cc33142612221c2c4630709128e6148c3b095105de5c1817717011256484833f08b1122620089f68907243c163848088fb307c4e985590a4909fe25c827f0ac911d6498830488df22546a68736854b0b1c152430186020ba222cc3a10dd6203a152c0e10549111622286230c61112e48888c111d110fe44f86e90e3910be3198562884703140fe4413964a112a1fdc90511961b8a1f8c09b099d04b609687aa87b3242c48780e1055e17621e0c52f122105065b681408727272411641c5838a264a1c8c01703b50e1e19a86230b9106061f5818081eb242437480f48303238c0c0433387f227f42e1426d857209b2198c91f04d908b65b68b75045a136216bc2391419050e5098142851313dc01b8980845f309c117426d8e26108a0a0c9c90281031e4e48632818b031c062424590de12ac4e6422f89e2168a116cb550f71084e6378212844f0a2448742198f9a243a10bc45d13990316062842a842b104c69083fa83c72a6404c8b5516be2dd44818901008a25340f0c0bd12cd060637d824482c32c742a883250945057627c890682b7116443784610e81050e4fb81e30a9905065ba856282631b9422040ad81520e4c0564117920e0fdc3f8410d8432211c10b82510f2217542114109921e038c38540f58d922422076c1990bda056a053c2fb16ae1ed2029c2f312bd01061b5804080431f3c1fc846e803f0abc076401d8cc2028c48680010c821f3c483801f120614bc010801d014e06fc30e80f512120bcc48182af119a098c130842f019a085c12885d50c0e045c0fe8003012606ec029857881eb029c30e81bf003a24241798021003e1f3c33086410e02028c486800101ea0bcc48389030a5e17b4403819703fa1e943cb8093055e0a64424826108f61754066814102ae1dc207ac9050f921a5c15780e90bb1029e38086610c82183c43c80210f9e241c481852f014e1ea43cc882111f9029e38086610c82183c439801f0efa0dc41fa401d9206007c00e86610e02))))) (q (q (q (ReplayFast.packedGroup 6 0x175448480f507521e2c1a8848308420f2c2ad40678506016c01f88e31206243c48585d500ce067c0d081eb05e61a3c17687c9060e030c01187910e5a27f41ed890080cf0a0c481890b0baa24142c087590abd008e4d2819f018617540d082f303d6238c438887910f6219c01185d503420ea437f80cb0d0e0c040334023831a0e8c0c18067042e07f4233800306a213a40cc872d047608cc08489ab0e161a6415f81b7097e246c131810d01f203fc01181a6831b0bcc386810907b6240434c8409097d060e48688e30c7e249c0c18193031a24044c38263036e042423f41a1921203d41d4878b0195067e00a81d2807f240c141890b0baa0b8448483a90f160d1410981a1033e243401f890b00b6084c64182e112121e2c48183a9050617541f585b30b5216e4656820b121e19fc485420b853e34840a141a1819624fc1c381a1093607e422082f70209067e01f821312060a0c487890b074a1984105403f84260a0c481890b121e0b8448483450f160ea42ea84a500b60a0c487890b05c224240cf8903042600fc48680c3068a1e2c1d485d50b520f8c48f81f9053e0cfc22085c9066e188c427830b03ce1ac41bf44a581960e1c0d082af09361bcc252449b81aa0fc214fc351053e108406c833a8427240c02d828312160b84484856f068a1e2c1d48c6d19de175460f8a8306ae24145b58587096617b42c08c330802126c1b084a906a21edc1af80cb0426108454c85bf0b7232b406c80eb172e12e41ef82fb0ca6275420e834d0a0a2434680840319061a02282c49d109e14122c0c905050617b4481890b0a42175406185810e1a0c6a2c0c283121e242c484819f018617b448185210f160ea42ea891f03f21ef42c0890f058a26aa2c0c90d093a18ac44488b48abf1c34061897a87e3020c04d894680cf24041f885f300cd10fe484827b0be10686484833f0f160ea438881fd0c960682180c3a9067e10fa141c9071216243c073821882cb24c418b848e81db10bc28783171616197a05bc4a10a66203202dc0b71206160429785d500b603b405a852f0612242c3478909113e048a076c90d109e191c24982b5076621a43b9405b8b0202dc48185d50caa02dc48185810a5e1754180890b121e007415786a312021acc184868f121203d41d4878b0dd2227c40b800306a20d84241855b0abe032c41184a1084218c413286af01b2046414184b70a06059402d80ec8d67242c48782af0a5e24142f685750bb11956486815d121e039c48586550bb11a8e29785d507ba0be44a045bd909e344c43787ed0125160648585bd121d15ce48283b70b0215ca2dec90701ce0abc2ec40f592121e2c07a42c785fa048a05bc9030b7a1754487890b05c224241d48345058e198448b80b7016a1f3c10c81850de611dc06a855a816f240c2de890f12160b84484834506020b1c33089171a4202dc656878b075217543518c8304162434427867f02860d441b080cb0842128431880d912c11a8e3308917121224142dd87cf0fc9050e5418135163a24341e38a9918da10046198c1f06ae120404d854710a618ac5b684b302c20a5c5ba864d0ca610740a18b5501bd082e17089090f160ea42ea830904b60b94111866f0c62082c00f89e0858f0c042de890f12160b8448480b7195a33bc2b78c6d15060b1c4868cff0c8e213c04986a3012e1e4c4378c831a421a6a351c301058e2434323884f01260f1c54c85bd12160b8448480b7195a240c1a2878b18da10046198c1f15060d5c24d8c83070e0f6409a84b90aae120404d854710a60584690894b0c9a194c20e862b16da2dd40a18b5501bd1a6e33f8b5506ae04d425c8557163a05dc2008c33183e2d7c3da864d0ca61074237834d06f22dd43198b6d0d1b1a3408e467f81c208620a1ccff121a13644a681428c57232c24e85ed13f11206484833f0f160ea438881fd03f203544904387921214ac1c38916858f16f4481890b05c224241a2878b07520b1c31580b4858f243c4858301074a16f4481890b05c224241a2878b0752175448285ed0cfe243c48582c7090119fe24d8351088a1084261867e874b0b84484878b12060ea4184825b066e1ef41d286c706c21eb442b87a28cff125c444449b92120cfc2e183350342126c325c2fd124102de1f580b68c570c2412d82e5066e088c4ef81228aeb039c2ba45c392120ea43c587bd120a02d424d85bb0b92188c4d445bd92161f3c48341439866050a180c62b12060c04485852f0baa243c386870b11aa1bcc48f85c28a8b1bcc48f43cb82322222180c90b0c960c04481862b068a16f43c5890f055e0b8438585cb0de6035448f87e10dce265201fc3090b3e0cdc1a285d50f160ea412d84b10c46245c2af81230ab625141e583510ef20f8431885451202082c129803f13c1192e386890a8c57241c386890a8aeb23542ba443f8c5210fa2f8c8a90be116f64858905120618ac2ea8521018617b438685bc8c57242c386890688bb2a0c09a8161139210a65578aad017611743254301920624241808429120e1c3448544298baa1d6447d870d12150c0648482e112150bb61768300870b241c2f68428842f085c1c281fc81ef185c07b460193d218022ffcc830bf114ee46f85fe817b241429d86ba805b02f4016419d8f52094c0ce46198cae33bc485886f0d9e18aa26bccef0c32) (q (ReplayFast.packedGroup 6 0x44c00d890b090604d425c85570476016c1e38a99033e252c32686530806213c69088d911be072448185d5195a0d5425d840f00d231bc20e80b7172e06144ea810b104a10e41a684f1107631dc01c8601112a135c6418c8a830b00fc4888113120608ec03d81c9120a02dc5cb84011866307c54183571216120c09a84b90aae016c1e38a99033e252c32686530baa0d54207806918de10742878b1d055e0a142018d21195a19b42b4832507260d340a084f118ee180444a84d71906322a05bc07d016d05661f1863106e614a431c4069879e12844d4405b807e2444089801b11b2237c481890b121a061402d848312120ea4488889f0f1617b40e4852f0baa16ec31a86e9101a203c261849702360aac160815900dd016e481890b121a100c680803f1a4201ec2008c3319de32b460f8a8306ae120c09a84b90aae061c5cb83df0ca6067c4a589d512460ca410e807b121a00fc48881130036242c2418187172e240c157811f1532067c46681850806340469088d911be33bc6568b55080230cc5418357026a12e42ab8c1f07be194c4a589d512460ca458e803f0426093c641803f1222231408985ed0baa12ec027866d0cae189c3b7834d18de0ea4374805b0e2e0d8422f88890a1a09ec034424f984e2c2c08e8104843b144c6138212830f1f3c485418584762434482890b0806340401f89110226348403d84011866240c6778cad183e2a0c1578483163a04d414b84f90c9a194c0c287cf121506165cb89d512460ca408f8a990216309c109411f8a5e0be43d383691146162c23d86410cc21b7200dc11f022600fc48181851222230410e89090c8e242c157884f039214bc00d890b055e039c2ec401b91fa0f8c1b9801b0932061c02b41859222242c0e4852f062a006c3e087cf0309061e4b6881082172db40cf8b7511f20c5c085411f92160abc01f89110226240c297818715060d5c14681350972155c58e807b080230cc01f89110226240c2978c1f023e2c2c08e824f0f9e242a127cb97124a0f7c54c865308ba252c4ea8923065205fc5aa8104830f24142f685750bb105fe485890d080634046778cad1a42095a08fc90d0226072411d803f1222240c29785d509760ccc05b89ad00f610046198c1f15060d5c14681350972155c58e82970c9a194c01f89110226240c11d81c9121a175429784bb066602dc5cb89d512460ca469086e11532143c48584031a0233bc656825702172db40cf8b75163a2d5408640b786aa0c3448582af0baa039c08f819502fe061c085824f12121e2c44f83a9016d093e4ba824f042d0a3608981c9007e2444481852f12160a3414880e112160abc21d4291862a006c3e087cf03090a36485848312190a0e07082af0bb1095e60f8c271866248c109423b9206044c03d890b007e2444007c2af0baa24041ee85f3078e2434221800f053226e423d83d281571f3c35683d2801f24041b485f307ba0be43d380ab0c761904357800e841b0b14476407b8226240c01f823b00f608b40ff407b847600fc488811312162424157820d08ce042403d8699065e1a540ee85ca841b00fc4888113120608ec4848283121a094c10b852f11fa0f9c1f18373062a006a0ffc90d1222242c40b82af068a0ea43c5852f0baa1ba422588c10f861f041b9829b054618c4102838304ae03a406586a9051a07fc25f820d0e590a360d0814b1046124c393839504c90a0e48582af0b3908ee48581131202240c01f89110a5e27f406188a28467244417c8373089508b616289aa842f01f41df419b96da2dd41bc83170459011602287b70335084e64189d70c9d02665b68a8316160bd45af8b75120a23e40698099062202540f0420b95060bd45af8b7506f2136426784a683a70dcc148419f950604d40cf40559532240400c8054820b2a0c082419f96aa2d7a0c6c30103f905b63c583008227241c3e7890a821b2a0c26d842e820b03b4214842e80b717841d4878b0dd21c5c180810503f900fe481805b050600fc4858113121e238c3c1876d05c224241d4834504321bcc2cc810d13be088a089c90b007e240c141805b016a044c43389a510f205b418481230d1e24220b6c90d09260a3a089c903050600fc485890f1a4202d43c98cad011e025c43785d5150624dc4848c6d19060ea43c583450ade33bc0898cff0d36175405a893712120ea43c5834502262434249870b139626ac379810d01aa184c48f891702da1f82089c93712120c2412d82e5066e088c4ef8144821b0b1c2cc40ff8ab2243a033c7830baa24241d483450b561b940658711070e17241578113037e158201fc9030506175402d890f121600fc43388e3134a21ec43c887100ce007407f81a103d61a3c0868309121a11241e3884f073a0e5c48081830f221cb20c1c0cb03fa0e6c1578409078504364818283121e242c07f803f120a10cc2ea8067003a1abc3e7897a81ff00fc485890f00ce007402d8283134a219c48185a90b720054318890d01f207ac17987c900b6242c141803f002a2434481890f10ce26942d483e30b72019c00e863101f2320c20183dd153216fc5cb83e7080230cc4718cad1a4221e46778c1f15060d5c4828b6b0b0e12cc1ef8653089e14945aa8483119a12e415887b516be19b449889d50a260c144918c2709e231e4194847d0c02195c2f5828c81f3) (ReplayFast.packedGroup 6 0x1f5c15782870786033402b8777079a044a072c0070276240c4828911118a15cc02280b50b0e2a0c1ab8b6b0966008c2008c33183e03945cb83df0ca603dc1ee8a9902b610741948c6f1246016c4ea84a90f6e0bec07584b882b70114482891101ca34845cb8d010046072433389031216100c6778181195a161c5b58c33183e2a0c1ab8483033e04d45ba85130972029c1bc8c271246084a0acc9090f160ea431a83450b76227c406811b0355044e4ec841104c503de01184011866240c482858715060d5c5b584b3183e03945cb83df0ca624446908d01008a0724333890b016a100c67785ed07a2060465685f716160abc46682f5023e15a425c80a71532114c4ea85131246309c194821281cb1f3c48540d3920601142ea80e4816f041430f40a588ee15da03ec90b080633bc4848c6f037631dc25384751a0231bc2ff860101ee221444a842a80b71e2c0c640558c8e230403e8323042e0d1c1e6819c808b243c48380e712160abc2ec403f95320ac458e8b0b15060114254816480470154003890f12161c2c0748903007e1c3403d89050d2e008c2ea83a902761bcc48f80d500b6156c1798a0880f723542ea854512f5016e48183a90f1617540658007027607d406a812307e2120202ac0231222240c01f8345000e04ec485890f0e1a1a2c116890d046607fc480403f92161c34483403988c210fa011c90f120600fc48385d500722424003813b03d611b43ac85af12160bcc38581091356157c06180e905962414451869712b224040db887910ce094c0e387f91096098c3b98293004501165858a9915062c7415880550acd00fe386890a807324244858039007e0abc08480450d3207a434a81dd1355011648180070276240446488a2807f242c073870a807324440c089070e1a242a003c90f0226001c01f81811221001e089803f120601ec02d80070037244448483cf0752227c3c581c90a5e1754323844b0dd21f0c1b984b1101e18c403483830cde1a0c39183f4800f016c427801b0226072401f8911120614bc2ea8039062a0f3403f800703a60f8c0bd400796da044c03d803f122200e467f805b078e2a64485801b1a42236446f84011866240c6778cad183e2a0c1ab800716160bd425c82f10aae193432980a500f610046198c1f15060d5c0038b0b05ea12e42ab82f10c9a194c5b68113007e244401c8cff00b60f1c54c801b1a42236446f890319de242c65683e113fa2e5c4ea828312462c74194811d08ba2dd40698c27008a084a052c46905062c7408e845d03362dd44918329014a044c4858903007e244403d801b11be236402d80390392199c1418b1d08d22c2c67f83c7153234846778cad183e2a0c2df804516aa0ac40f18c27042502965cb80d3184e13c4255821319de17fc4428113039200fc4888315078e2a64427890312162a0c68982450a86101c1f186310032123c1b983cf060a31bc63c8617044101fe323884f09260a3c1d988630ee501162ea815b048a0d441b086c70702145c2124007822601ec01f891100720c5467f805b0036348446c88df080230cc48185d519de242c6568a8306ae0d540348c6f008a2e5c1418b1d026a0a5c2a789d50ca60d3420e85ff000e00fc48881131206175403d805b00720c541aa806918de10046198a8306ae01145cb890b0476006c14181350a9e194c20e8b1d052e27541a685ff0a1e33fc1e38a991a42236446f852f19de32b41f080210bce1094332862718ee13c40a08325014a320c3b7400788d216c4003862719061dba003c3550baa344468984af02b621bc41383a308421e3c2c48006808b00fc48881131206175403d805b00720c541aa806918de143c5b681c90cce33fc1e38a990036348446c88df047610046198cef121632b460f8a8306ae01f42df846916aa16c423283d9163a04d414b8b5f0c9a2dd4329841d048a01141a685ff0c4e320c3b74045852e0e4c1bc81e1064900e601f891100b6230448582af02260724481852f00721274022805b0072127408985ed1216191c01f891111820abc427801b0392240c29785d500fe15fc2bd83bb06e619a413b81510ee61ddc17e886513b2177a03fc11300b601ec01f89111216240c2ea823b007217b403f82af07c202aa03fc4690a5e01fc3e7890a80ff2e5c2418b1d150601fc24e884f039214bc2ea84bb081e013c05b888b079a168c0ac862a80ff2c2c08e8b550b0e10046198c1f06ae04d425c8557078e2a640cf894b0c9a194c157828508063484656866d0ad201fc1bc8923065203b461384f1095618ac0b68c6f18ee180444a84d71906322a022c3d506e619a414383c3019a15dc3bb83cd13b2106201cc07b080230cc60f8a8306ae00fc48881131216120c09a84b90aae08ec02d83c71532067c4a5864d0ca6100c69089030a5e33bc656890516da2d5401c8b0b0562082c49183290f9e2e5c022810b02ee309c278893109560c142ff8c79110a180444a860b0bd228142e884b51a32181c67980f70a0e31ba022c90b047600fc02d87cf172e01ec2008c33183e2a0c1ab8483026a12e42ab83c71532067c4a5864d0ca624145b6890316aa00e4585820b12460ca41588b1d055e0a142018d21195a19b42b48045184e13c42558165060a31e4300889509ae320c6454039920a01ec2008c33183e2a0c1ab803f1222))) (q (ReplayFast.packedGroup 6 0x33bc3328c7709e2042c34681048033243c02b8007006e011448180230032006c09e890907521e2c1e38901109e191c2ea804300660d441b0809301961284210831d0cc20f84357852901b2118c11280a9093213fc01e8342806734840198043195a001c4818023008a00dc00c801b00ae242c076813b055e1a7c64181428067242c20185391206006467789090ade31b401184011866001c02b8037008a006c09c8b97183e2a0c1ab8b5508ca0f7c329841d0276120404d862b16da01b44298a0113aa0d3432c8043195a22142a383c7153204d406f8537126213c41828c770c2e277450b860b0065010e48180191216019c0224033800e240c0118045006e006400d890b01da2424677856f18da32b440d8cf30c1e15742798d150c360c9c64186148033243c0038057003207ac4ae803305ce242a019c023008a00640f5800700ae04e401b83c71202213c48185d50276060446080a3002a057443388790e5a0fc43c880330086011401b800700a9010e003813b00ae00640118903008a175401b801502720574433894910f623040c083c71202213c0e48647012606743d1890b055e02dc18a83cd1216175409d86710bb20efc01483e102e601e427581b701a500ce224839d0306242a00cc045004600643308911000e00dc48180550baa11241ce813b040a242c15785d90f9e00a407486a9065e06dc34a8147133e010c0a481cb0065015648582af003e17644d5802904ea09c4197869507861aa406682050aee14a200cca8306ae01f409a84b90aae2c7401b8911004601140c0890303920f1c54c8901109e191c02b84011866001c09d8c1f0126030467f8315079a348402a8b9707be194c0728b5516be1ed44ea8923065200641f185b112220604656839700b631bc641861880330dcc1cc81d30892097422584ed09a62db412a861d11b2237c637840716622dd40fe8853069a037c086820f09e20062072c023080230cc541835700fa04d425c8557183e001c01b8911008a060448180c1062a01545cb83df0ca604ec6908cff0c8e213c0498b1d078e2a643d181a50d82083c315854710a62d545b6829702c20c9408280df13aa309c278892309560ca400c40d387320e741cb8395133d01561e38901109e015200cc5ff16aa01140118911030232b401b8cef12160f1c54c84011866307c5418931060a31e43008665040226fc30b801918de0b440698b0a8183072448582af12220f1c48080b7921623044278647027619c400f89ab0bb209d4138802907860cbc0668695067a01e41e6867680fb242c157869e806f001c4818023008a243c03e8057121a00dc07580ed150604d41ab8b5500da1ed42b28b5f163a24244858401186604e45cb8c1f08ca0f7c329895d1a42086415789ab11aa1bcc42b82c3057a0c4c06a861105fe03944808a9905de32b40608325016d03b648483a90f16175409d82d9107a073c06687d904c103ae4858483121900de03e800700ae25740f58037081a242a072c903008a1754011800702760fac1f8812e806f01f40f5890d00ae243c00382d9027e26ac48582190d521a5401b826f04c501f64868903008a1754003813b1222072403e890901ea06843c583a9113e242c1a883e30842203406c84c3090620f408d81190b6a16a415540d386aa240c02285d5000e04ec3c583a9113e14cc38b869d088a24f203ec045004624440c0890f121a240c2008c33183e2a0c1ab890b09060abc0078b1d026a12e45aa855716be1ed43268653119a15a43e78b97023e275454c8923064a03b4194817e80af240c02280b5004603ac48180070276011448285ed07f6232c2b9854b093a213c07b864701ca32b402b8d2100fa33bc48589090b760d142b783a90f1631b42c38a8306ae2dac25984011866307c3e780f9172e04d406983df04fe170c437833f03fa194c1a686e70c522484302841d1906155423787770fde33fa07cc90f055e03842ec40f781d601f402b8903008a175400a81a081d703940118057120601f4484856f18da24142c38a8306ae2dac259800701d6011448285ed121a243c481807d121624242dd802300ae001c09d801d113e26a435780f881d7242c48684031a0232b4690890f19de10046198c1f06ae1f3c2218b97026a0f7c13f8653069a1074641846e81cb243c481807d12160114033c3eb00cd01f603e890e814f007443c844e80fb0114482802300ae17b41e88903016a07ac2c38a8306ae2dac25985d5080230cc003813b183e03943318661195a348403e85710c8e232c427849d07aa0edc35783ed121633bc23482f3055e21bc3e785b1190626ac34f8b9712f604d41ef801504fe194c173892304e60ca467f839508de098c1a6820918dd01f601180e51a42198c6568661008a241402b85ed07a2240c05a81eb0b0e2a0c1ab8b6b096617542008c33000e04ec60f890d08ae26ac09a84b9014e09fc326803112460ca448582f3055e08643e785e30d5a15d45cb8573114625ec54c8631092e07c41b088cd033e144c61384f1021e12ac43c805b059e2c2c5aa807c81cb242c15788570046240c48280070276011402b890b03d60bcc2f18573016a0abc2f683d10baa1d4435683ed0645015e4828903008a1754003813b122205644878911008a0724333890512162314003813b01ca213c24e83d506e6) (q (ReplayFast.packedGroup 6 0x51e48388d300a1050e48786f3112d04be40d812e80b30164487413f8f32241c1f589950cd61bf2017c84f120a12742f6852105a600bc004c8e1001104be19586ed063e04ba09ec67b126a04be036812e80b7016c10a8a048273322c40d811e826317d40e284cc825f01e40e08a04824f241c1fb85f30976174c50188a50696172c21a86b9053202742b5411f8c5e18f40368a05038201e403e8d1111621eea08ec6f500e9046e04d8044810f284402e808682330da4477410f92120cfc087871882271ea43cc8064821f1ba444f83a7101d029e4628527077a029a086c9090a42213c24e88cb0c8e15c416983fb0ae6024c2be858307ea27e445687970f4a1cbc40e88a90a7e1102085c84f0c8e125439183610755039e487890b01ce0abc2ec40ed8f2603b2017c1c3005d04160df822281e703cc48440f98b5a242207bc9010f420752053c09d012e023c2fd80a681e71dec09840ed8f6e164428e409f92221bc4079809f01d903ce48886f1071903b629a825c8067243c003803d006603ca075c8e5000d03464728006818b1e6400c864701a203141ce893281cb0c6400c40e192120cfc40740c99866284c0644069839224243c583a9113e175400c800700d2012c349839e80af015c645876f110a206c50b862f01ca038467f84031215038618f80e081cb1bb43448067140a174403e8cef0f75038603380790c85037e44a80dd926a01e206dc2cd0bdd036626585ee8147028c26540d78102132a063c0c70ac500263cd800881a7006414584230b41031606286b501ae0372066c1f3133d011e3cc80468193100402a40c182d223e205fc901088e0ed205bc90906820cfc11840218a3e1d8428e401f9866128a00cc0211202243400f80b7120a001c05f89070032234c189824703ee07d403a40bf91ca001a00cc903000e243c15b80211202006448386ad07b502ee19f851700dd02de01083d0814f00bc0fe84910af501fe5aa87b4802701fc486400d801a004a051c357024e04d2040c55106ea104a03ecd1b0b1901e668c858c80db34842e340679a4217a202dcd210c49015e20e85f880ab0ca432b40539392252a022c5210c55006e00d801e808708b4487403d80220e42016c0db0c590086016801f0042001c4f9890311ca1a2a01bc90f1216225c0748958805b2434010890f003e00b44828417000e04fc15b8055002206cc064402d800e00b400387f7003e001c481802113e6234c028402d8fee241a010c021000e2394483402180422394003402195060d5c01e813509722d543da8b5f0042240c29085870bda2c74486801f121e348463689091a02001c5cb89d501b600dc25d850f06ca1a8431088a3195a242c67783e707c60fe454c89b70806135411a8c83057a0b0c31680a70ade1074237848911f218cc1928aaf155a02fc0164037950600f409a835709722d545cb80db0f6a275448185d50042148448483a9163a34844878c6d003e34044868007161611b415b811d0c5a10744858cef080600dc4698006806f01444bd88a3195a0fe454c89b7190600dc2ec856f09121bcc23789850dd222f201ec90d121e0384113403796aa2a0c58582f516be041448140218042241c00f8905027205d2014c335004718c440c40219212007c0108905120624342ea813b121e001c09f8055056e17644d583a90de60a244854021921a007c4878905061200844848903066e096c00382b70752175447289ab0bb21bcc1ad80ef0d161cb43c68133128a1924065890b003a18c2010c007121a1354485401f92062a0c1ab8007121a010c48584bd026a12e42ab8b1d09aa100c6778037122214bc2ea805300462a6402b89090ade31b45cb8d21007a340400f84c9190601144858007121e010c486801f007a132464182ad09aa215c54184bd026a2c7401b88d3080633bc488852f0baa014c0118a9900ae242444f83a90dd215bc6368b971a4234041ab850f00420bc42a789d50c5a107432b868502820c94014880f06aa12a421c833e808b2c2c08e845d12962754140862d083a195c3428b550209008646285ed060600840224057800e010c01e82390e5a07a40f68055921e0adc35485d880a71fdc00340458dd22014027833f0e321ea44da40439222060401b403d920200dc48885d50a5e001c3fb8023921e001c26884c7004500de48387f7000d00ce0408454805b02ec0164029800e1a440bc4023856e176200cc7f7000f243c0198057000e008c00c8903008a04ec014890b00a6242409180d50de60862014c1390baa213c249802902ba21e415a4033921e001c481804500ae0064011890d0052257409d890b0b3e0abc48485d902461bcc06a402982760b74283890f12162424157801f13561a5c34a81b704de23ca011c019120601142ea8023000e04ec48880331216243c0e4884f0926006c00787cf007a244405283cd121e242c157884f0926120c02a85d90052235441280e9065e24444608647135609d434a86a900f20814191837304ba1af43a287d711b2237c01b403d873201fc1f188fa806f06bc1e44033921e011448180191222001c09d803318de227c0914033808a240c00c890b055e008c488800f121a025c047886f1a0206046568057080230cc54183571a42120c3e78b1d026a2e5c08f8b550972036c54c8b5f0f6a194c4ea841d069a) (ReplayFast.packedGroup 6 0x39c48382bb163a00a4485800916aa036c16689af18da33bc024856f0006320c2008c33195a2e5c0378c1f07be194c3778885000a020c04d8045027a22543b7834d13aa01fc2e08550800b01bc073890705762c74014890b00122d5416689af18da01242b78003190632b45cb8005112a1dbc1a689d500fe154454c835f090100160048cad19de320c024856f121600a44d78c6d080230cc07382bb163a2d5406d8b9700de307c1ef86530dde221420180030c1604f4036884f140a070403c862f1036322c4e387c5000a039c48382bb09760c0c2404005800a0864379824680df00240284049801201ac3a189088053039c48380030a4200a444f812300520074001804901ce241c15d86e90bda14842ea80f50b760ea43c589a90cba0d8435787e50296125c2be815711be01bc2814049801201ac3a1402992120024035874280070024024890b0006243467f802900b6320c2b784011866039c15d83c715320dd45cb85510a9e194c0048905135e31b43778b1d052e27541a6876f195a22541958c1f16da33bc49a863d00da28140e0807900fa344468987bb10520a5440d89a31916271c3e288f916aa1ca202dc143057100a6001890d0c8e039c48382bb109e012444f88c10052124c3cf812d10b20a3c306836706e60544059402981ce241c001890d0092007402d86e9062a227c29781c907521e2c01489a90216052a02dc00900d61d0a001c90b009215bc073890705762c7427c8b6d120a00240358c83080230cc6568b97061a1d0c636818b00a22d5460f82cd07be194c37780910012014460f890b16aa0abc035874318da01242b78b6d190610046198cad01ce241c15d8b97003a021c394805b1036322c4e387c511f205dc2c286e9102e03d41d4878b000612dc082405b801232b464180490ade0144035890b0e8631b40738b97120e0aec58e801d010e0a5c4ea834d0ede225444f86e9080230cc27c8c1f07be194c377840319de2214305862f00f2016c68a87bb1a020054050889f0a5e174c207834f03ce116439283a1028a042a050c3a90f1604cc4d54091843203a407186f313c2035411586bf05fe26ac15e875701f605a40c48a0113aa0d343b78895065602440c880fd034e058c1d48248812300143e289c71916206c677811e810f241c29785511532121c292405180b20ae2024c00900d61d0c4844009921e039c48382bb0092021c4f18901120a17b4290849d05a601443ed8009098e1c2c48540098afa1274483800906ca17b429084e70bae0282043c90d08da0146024808701ce0144482408781ce241c48283e50f32198c48285ed0a421abc32083f50a7a0b4c27084df11350126487890b02ba039c48382bb010e240407780490a5e14ac296849f01ee0fdc48589af01f21b9406185f312be2684048813b0c261e743bd80010c460df4111805f04a204242ca80fe8123245c048836301e6272c26e40f988da243207bc90b01ce241c024852f135e2422024c0ef01ce0aec04381191216240407b89070be60fdc35082af0ef61b9410c846d13561ab408b86db121a0a6402484e70292236c47081bf0b9e03e424980a08233039c04389011212242c07b89ae822f1c2c074816081ef241c2f980c3059103be07389070576021c48582af120217cc1fb80f70cc6086446a82a3023102a650c8906810f242c0738907010e131c10c40a192121b944e589ab0a020564024408781ce241c15d812b0262242c0778153055e2424372877b00d6094c0c5815d0212272c4d588870142035415f8237010e20d443f81910252049c1d48132810f039c48382bb025604c448580ef02a6028416d811707fa0ffc00a895f05d621fc35281910152021c1b586cb06fe1c6a0a9c6470cc61e6442786bd0d8a1b0c483890910660d84004815d01aa03cc2498825055605540a9815b120e22e41a583c90bae139a0adc60d02b6236c10f82a082b7191c3318799109e1af43628907121220cc1b0800904321bcc35f80d509ce0ec407985d7079209ec1bb88b906b105660df806f11e103be48580e7121a0c2409582190de6241c2ea80ef09cd02860d180a08263039c4838131098e086448541318256039c483815902620b6c47189af1215056609580e7120e243416f85d509cd04c600a89af1215007600e890a8257242c09880e7120e17cc0cc812902b104164858267020a0992094c15b04a601ac01d818b02ba26ac0588a15106a0afc11b808705d621fc07f86a5031204ac09481fa82b3242c0b28909033204c40ad815901ce241c4ce85f304a601ac01d818b02ba26ac10c80b1142a035415f8237010e1aa409581fb042203cc0af89090dca1dec483852f002a2304448883104be07341b9415f92be0bac43f86a5031204a60af812882cb1f6c0984161821225620adc2cb04b104c60ad80e7120e05642f386630f32191c1fa86c30d8a011c48486e502c2236c098416181ce04fc4844159921a11b40ac415b9216039c4838181135d0566485815d01ce241c0ad86e51216198c3cc890d02b2035435f85c5055e215c091875082bb1bcc10c415b921207ac484890d02b3039c483899d0612242c17982e9027620d41c4414992020d744bc8714821f23140738907057617b402788cf021d04be11787c50ede271c44a8c8b025d04f64868d01080604f209cc8950271)))) (q (q (ReplayFast.packedGroup 6 0x241a013c01307ba0344483401b81a2241c00983e3003a244400c83e706e6001c48581bd00160f84460864706460acc0f7836f082225fc427860900360ebc1b08026803b004c1f0800b04f2001a009c01301a2241a00dc007121e0ab400c884f0c8e2792009c001003a006c00e89110026001c487890b055a002c35684bd054600a411c803d0e5a07b403a40298dd200644608901006e235c2ee40138026242400e8025003a24444808007121e0adc2ec87f711aa0f6a012c00b000e08e4488852f003223042ea890f0e5a07bc48582ad037a17642e582710786267c1348025073a107c10181da8027002c00389090472004c01e872d03da01d2009c00112021e9c00e89110a5e175400c80eb109e00dc0c7836911f625dc00981fc804f006400086470d6a1df41b8401d804e0074482402781a2175400388d312f50076013801d12120ea4487800b0baa001c014890b136e057406a872d04da1e4409989b30d261392014c01d12120ea42ea88ea804f000400c83c7120100760008019000e002c4f983c71201002e00583eb01a2241a005c00b1212006400e80271216006400589090efe16ac00080470dca001c4ad80d1027e051c482868b112e26dc1d485d50196234c4278051012e027402a402781a2241a00ec911013e238c06889068017002c1f580d1120d002e00e80d10015007648880d10d15002e0008019109e241c2ea800b0d160072005c90507aa25ec1c284c311b60314294802e8003000406889068003002c487890b0002057448f40018baa012400580451212001c48580d1005216bc06188e712021324013800113e10126487800b008a00a4003875913fa27cc22689010fe2235415b81df0539011602289090dca0fac014800b000e0344054890b13e2188c1d6814313410116003890f056e0fac2ea8029009203440224049920a23242e64045805217541f5800b11f60072014c02901a2241a014c00b000e13240248029123e0f740fa8027120100a6014800b000e012402d89090e9a0344041809b0032025c02289050baa0e8c485814301860354034825306621a4c2844069874624042b689090106025c480844701c2122c19a405b800e1d644f9844d0f5202fa024c029132217541d180190ece1da43b68427022a041c1bd4029805224241d4800b000e034448385d51216016c01b804913221dfc06540498286247c024405b8052001c00580d1120e243c485821900f6241406189b70baa24241d4814301aa016c09185a5055204dc271405b8052002c0688907121e242c10c807b0902241202ac90f01a2241c2ea89090752001c0a180d512be04cc4ed85a501a5014648486e50efe0ea4003890f056e0cfc05b85fd0202164a024c72d0f22032a013c007121e11fc38486f3004d00de48083dd13d900a6003890f056e002c00c802913e609e448088e507c2278c48385d50be6242c05589ae8053002c0038037099226ac003802903ba163a01bc0370016006448089e311c6007201bc0d1120d00a60f582d6803b243c003890b055a225c0de82f304c2009401b400b80160344483400b9216034400589011222175429783dd0a62001c48782ad003223042d7852309a217cc46c864508e61f0410685790326180c07284df0e29002e06889110d16002c003803d02121a62005c9110a5e0064484844b0f8601a2001c00300160f44482400b800624041e3890d0016039c4838003120214bc00e85228017242c10c80e901c6235418989e0800b23e432d4003990610046198009195a039c48382bb163a2e5c03580030b0e14842f68029009215bc4858cef000a2dac05a800b00aa039c48382bb163a000c2c3800516d6002c05a8cef121601242b780290a42320c2008c33001232b45cb8051183e0f7c329805b0106026c2b98045061e167c63686ef110a04f444a876f069a275417d85c101ad016e02880e7120e0aec00280b50092000c2f6852100120dc402d88cb109e191c1ea854b00de01ac3a1406f821a198429486af019e1b4419f81fd0d56065c314860503f21fbc22d88bb02fa15542a984e480b7100461980e7120e0aec58e80030b0e00145b5800b172e307c1ef8653016a33bc48580490ade00a42908c83001232b402d800900d61d0a02dcc6d0dde221409e88950ede0d344ea82fb01ae2a643d3836904960ea43c5835f0b161c440b8838a80ab243467f88cb125601bc38f8a99183e01f406b83df05f6194c4ea892300aa221433d806d140a070403c8935112a1dbc1a6874318d901460048050800b242c024856f0052000c64184011866002465680e7120e0aec58e8b97135e31b4002890d19fe24ac54c855101ae01fc04780970f26013c437805b1616307c4fd8b5500a6031c01689d5019204ba03fc00300920014486892b1532242c2b7802901ce241c15d85ed001232b45cb806f00fe020c08d407f99de320c48589af18da10046198b1d0aa2036460f83df0ca61bbc44280d7121a33fc03e867b00da28140e08079126a22543b7834d13aa2d543da407d909e17b422880cf098e0862037c647119601ac08982ad05721cf428d81f90c6d001648580490052039c48382bb000617b4290800900d6001410884910afe062c10c88d501d2038c37982ab024a278406a822b05fe145409b81b1029e053427a89ab067217940d380fa800b) (q (ReplayFast.packedGroup 6 0x242427780c918da039c5cb890708020aec58e8c33109e1a9c0198037002a004c00c80d9003e0f7c3e28653138e008c04b809d00fe242c157856f19de00f429486ad08b21d1c3a580cf19060a5c3288056807b039c48383c1001e242422587ef092613bc00a86a7006e00cc01e890901ce241c15d83a108b21d1c3a585110b2d00f607389070782003c484844b06da016415d884f0d5e1014412836708f21f7421e86c304f6016a011c00f0012008c0738907121213bc00a83c1007a003c00480e7120e242401486a6807b203c1d0844b005e101429484788053039c48380370066213c1e0844b067e02ec3ff83610195008e48484ef0b8a0dc200cc2bb163a039c0408a0f153209ac0288b0a802724245978b310f26004c28c880f074e14741b880190f95007e007890909de00f41d0880f001e008c485800f12120e84073890709de002400a800100d62e5c15d8b1d00be040c00f82af0ce1007e1e38a99008e0dac00f81990bda02bc0a080b913f600a45854047909e1c8c1d540239212013403180e7120e01641e08022807b003c484805909de039c5cb8907057600f40f2802f008e06b40a0403d801e242402c80e71352241a014c78b0859007e07389070782175418d401590061ff420f4009801e24240738907121a00f435380090b4e16e42cd890b055e01f2004c0e7120e243400789090782112c0738907121a003c484803d0d4e00dc01980590576213c0178009121a00bc0738907001e242401e86a7006e00cc15d884f09de0f0429483a1101e191c3a3874b002a243407389070576124c412848d0091005624a808701760d840668724801300241b485f307de224c05587fb101225a43f38431086e0f5a004c90d121600bc0738907001e242401e86a7006e00cc000801f00d6016415d884f19fe13bc06486470b8a024c2de80090576243442780e7120e17b424e823f111e0aac0aa84948013002400a8113104a0fd436280288013039c5cb82bb163a2a642a8829713aa003c484856f01b233bc63684011866307c1ef8653069a1534442867b001201e449a889519061dba067c0e7120e0aec2f68a0a807b003c01e8908819b16a419d40cb81ce241c15d84fb0b4e13fa023ca9901ce241c15d8b1d13f62c2c02389a8801b243c157800d1435003e487890b0002000c07389070036003c03580cb01d2038c26040cb9216243c15785d8818b1bbc1a680c48193006c65640c58ede221444a80bf99de242c4868d01080602fa05ec885017902fe33d80be817b19ec05e40bf81ba002205ec0df0011027e446809f0ce5021e085845880db03b4484406781ce0aec0434003921e000c000401f803e009c1964009801201b4033400f801e244205bc2a7121d02d60ae890e816703d448840ad81ce162a055c0e70a922442054c0e707b62442053c0e712f5029607381571221028e0bc8910803f007c000402b80560002050c16f1221027e45f85ed006e13f426e80ba80430084005806b069100260048a0481370a642e5409996aa0aec58e80da81232d5415d8b1d059900262e88009038100a60148910802b00544884025804a2442047c8c51221021e0438910810b043c4884083814e2442036c00900d901fe052891080fb02ac488407b817a244203ac467122101be056891080d3081c488404b8096244202dc27d122101661e7891080ab205c4884051890e2442024c3b31221011e2078910808b0f4c488403f8f82244201ec6e9122100de46c89108067237c488402f8f862442016c541122100a613d820680430fe40428906801300244874019921218a424281a90f0a11aa00ac06b00ca1ea40dc4009857600a44d58019121a039c48380150012240401088c10be6002c14c87bf078e23040f283b903be07e437d82e28053242c07380c3120d0026485800b12060024001815d0e69009e0048000803311b400c40259182213429d40198032000c481402190f2220416a401f80120f0200ec2991355006e00d89111206039c345401b8016002448140138026006c3af851e8037004c01040198002240a009c75b0eba1472005c0011205001e48180018026006c484800b01a2001c483801d11a600644278025119614842f680cf00b2006400080071216243c4db827304e20ab400e88d3109e004c00a85d5003624241d483e1130a184400f82fd0f620cfc0664025800e241c4828059003f00640008007121626dc13a8013002a13dc08e401d921e000415280068003006c484801300160344000400b92221ba444f801d0032244446083e307ce002a00ec0d1120d002e1b9841e8003243c005890b002600043d4815d1041000600d89090016243c003801d004a241c48582ad0d5a006442785d50752191c00088cb0a4212742f6873d019e1834280839502aa267c25681f903a21cb2000c01b1212004c4878007190600945aa8b97120e242c4db801907ba00542ea83a9120a009c67780010c92057406a4001803624242b78c6d15062c7405181350f6a000401686ef001632b44428b6d120a275454c801d013200fc244801f0ede04e2013c905121e241c485801307ce006c48483a90c620cd4013816b0f1612c40ae80d4804f004c4838631003624241f383350032191c1f440259272001a00ec01312020f7406889068037006c01389011216007400580250066) (ReplayFast.packedGroup 5 0x241c1e08901049602b2000c003001e242444682bb163a003c00080130012039c00d8015099601ac03287a9056e2e5c2ec88d5000a039c48383c1001e242415d884f0d4e01a42258347006600dc01487470e961fbc202803d104a14441d089b10cf219f410d843e800b00144ea8b550f69001600982b70192100461980e7120e00ac32985d911aa003c000801b002a31b464189090ade1bbc27785c500d601943d48b97000a2db43a4809b0a3a33bc0428885161602fc01188950ede12245aa80c6800b004c15b80c9080230cc07389070056194c2ec88d5001e31b4000801b190624242b786ef09de171403580650f522e5c00c85870e92026c28e8cef010a221458580bf004622544e180048033003c484856f0f52320c6368019112a1dbc244800f121213bc2e280e7172e241c05185d50f1619d4348869300da215c3a8814108722c2c0114019801e31b464184011866039c483802b0ca624242b786ef064202fa00ac90900ce188c05140138026307c007890909de032463680e7172e241c20082bb163a30cc2b780150032039c0e4890680330064038849508b2019c1b080d907be194c00f82991355007e4858cef055e1ab404f829713aa320c062401985762c7400c866100ce132c0738b97003e27545aa87b4803f100461980e7172e307c15d8b1d0032198403380d907be194c00789090ade004c0648c6d069a15346778885017e2254641876e803300540078909002613bc064801f12fa006402387210752203a00cc2bb003e25f414c8015001e242427785c506e215bc07389070026307c1e080c918da2e5c2008b1d186623a42db8037121633bc157847b0032003c07382bb0026307c6368b9708022c7461987a71532154406b8039069a27545aa87b48073039c5cb82bb163a2a642a880d907be194c4848cef0ade0324636854d110a02fc44a8c830edd00661c583f50f6e190400c81e701b2132c09083df0ca6012404a82bb12fa212442a890909de171407389070002008c58583530a1626241c085e70836105401c404980a627541a6854d110a02fc44a8c830edd011e2008c3301ce2e5c60f82bb163a023c27c83df0ca6003c48484ef0b8a15bc636838b0f6e006464182970dde27541a6876f112a0c8405f401f802a003c48484ef0b8a0dc43d1836101650056007890901ce2e5c00f89d50ade004c0648c830029008e07389070782242415d8b1d13f62a6412580a30c4602b200fc2bb163a1e4c00c84cb01ce241c02982970106013c54c8240802b003c636834d080230cc0738b97183e0aec58e8793003203641ef86530dde1dbc44a8321017d004e60f8009001e))) (q (ReplayFast.packedGroup 4 0x39c5cb8091153215443da89d5001e005c48785d5002a00ec4df8253003a01146778037005200bc02388ab049a059c06180b70c6231b41218089183e029c405803116da017439489ab00260b2c0608004802f010c486400f8036002c4808909047a22aa002c00b058a33fc002822f183e075c0da8034800b005c002800f0179007e005801b055e172c17181d90d2a003200bc01b195900260738017009a002c482890f120e006c00b890b055e17b400f8009093a013c46a8021045202240248901007e026c020404f8e16242a026c0431219005e00089028023002c00880170981012e48385db097600aa003c00706d9000e0038002805f001c0174025800e0092024c00700f5011e0038074808b001c225403f800e01ba01ec007015100e6003804a806f001c3534033800e0292016c00700a900ae00380448053001c01f4027800e1012011c00709dd007e003838e803b001c4464019800e00b200ac3c1000f001c0008902800f242c00a8007016a0b8c0ef89aa802b009c481401382121b2a007c56f13dd002612986bb120100162b7854c8007039c5cb83df0142307a000c90f0012198400080030009002600180010012000448080e7120e003c484836900ee018400e83c48013039c00789091202241c1e0824b01590016007890901ce) (q (ReplayFast.packedGroup 3 0x241c001890f000a2434106803c800b00140738906800b240c0028909000e006c00580110019001e00580051212243c0398109065e007a002c0150576243c15780030be6001c014802f000a000c26280f0800b00cc151800501e1001e00a8044800b27d401285f3000e00741b1833b017611c43f987fb07e5000e487800b00362404129806b077e000c1f383e31212002400c8043000a2432004c00b1212102c1f383e30072008c4814005804e011448140038012000c0cc8901032a012c00d800b1212242c157802d1156022c046811111aa00ac2ea89028007242c00d800b0012240c15d890100d602c45aa80990006) (ReplayFast.packedGroup 0 0x12060004485890301ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100080a000000080002000000004000004084004000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100080a000000080002000000004000004084004000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100080a000000080002000000004000004084004000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 74, 86, 91, 98, 122, 157, 175, 205, 207, 215, 228, 234] 0x4100080a000000080002000000004000004084004000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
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
